import Predecessor.ModelPrograms
import FirstJump.Internal.Estimates.Content
import RR.ModelOvertCut

/-! A fair-cover proof of infinitely many hits, for sequences internal
to M. Clopen pieces larger than half a cylinder suffice. -/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open FirstJump.Internal.Shifted (AE NearFull dense_cylinder random_ae)
open FirstJump.Prescribed.Internal (OneGeneric)
noncomputable section
namespace LeastPred.Internal
open Classical Computes
universe u
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A G R V Z X Y : Real M} {i j k e w : N M}
set_option maxHeartbeats 2400000
set_option maxRecDepth 4800

open RR.Internal.Reading RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Internal.Shifted (hundred two)
open FirstJump.Internal.Estimates (compact_union)
variable {P T : Real M → Prop} {m n a b t : N M}


def Large (w : N M) (P : Real M → Prop) :=
  ∃ n, lo w ≤ n ∧ Local n P ∧
    ¬stretch (amt P (sample w) (lo w) n) (S (lo w)) ≤ pow n

theorem cylinder_mass (x : Real M) (h : m ≤ n) :
    stretch (amt universeSet x m n) m = pow n := by
  obtain ⟨t,rfl⟩ := apart h
  rw [amt,size_scale (blockR (univR M) _ _) (blockL (univL m) x (refl _))]
  change stretch (stretch (amt universeSet x m m) t) m = _
  rw [block_one,←stretch_assoc,comm t]
  rfl

theorem quarter (h : plus (stretch (times (hundred M) a) k) b ≤ stretch b k) :
    stretch a (two M) ≤ b := by
  have v := cancel_stretch (ll (leP _ _) h)
  have q : pow (two M) ≤ hundred M := ll (leQ _ _) (leQ _ _)
  rw [←power_left,times_comm]
  exact ll (left_mono a q) (by rw [times_comm];exact v)

theorem price_exception {U : Real M} (x : Real M) (l : m ≤ n)
    (h : plus (stretch (times (hundred M) (amt (stage U 0 n) x m n)) k)
      (amt universeSet x m n) ≤ stretch (amt universeSet x m n) k) :
    stretch (amt (stage U 0 n) x m n) (S (S m)) ≤ pow n := by
  have a := stretch_mono m (quarter h)
  rw [cylinder_mass x l,←stretch_assoc] at a
  simpa only [two,show (1:N M) = S 0 from rfl,sp,comm 0 m,p0] using a

theorem halves (p : t ≤ plus a b) (u : stretch a (S m) ≤ n) (v : stretch b (S m) ≤ n) :
    stretch t m ≤ n := by
  apply cancel_stretch (n:=1)
  rw [←stretch_assoc,show (1:N M) = S 0 from rfl,ps,p0,stretch_s n,stretch_zero]
  apply ll (stretch_mono _ p)
  rw [stretch_add]
  exact sum_mono u v

theorem price_scale (p : Region M P) (l : Local m P) (e : m ≤ n)
    (u : stretch (size P n) t ≤ pow n) : stretch (size P m) t ≤ pow m := by
  obtain ⟨j,rfl⟩ := apart e
  rw [size_scale p l,←stretch_assoc,comm j,stretch_assoc,pow,stretch_assoc 1] at u
  exact cancel_stretch u

theorem large_not_thin (z : NearFull P w) (d : Region M T) (t : Large w T) :
    ¬Thin (fun x => P x ∧ T x) (S (S (lo w))) := by
  obtain ⟨U,k,u,b⟩ := z
  obtain ⟨n,l,r,h⟩ := t
  rintro ⟨B,f,g⟩
  let m := lo w
  let a := sample w
  have v : Region M (onBlock T a m) := blockR d a m
  have q := blockL r a l
  obtain ⟨j,s,y⟩ := compact_union (E:=U) (j:=0) (B:=B) (k:=S (S m)) v q (by
    rintro x ⟨p,t⟩
    exact or_iff_not_imp_left.mpr fun e => g x ⟨u x p e,t⟩)
  apply h
  apply price_scale v q s
  have small := price_exception a (ll l s) (b j (ll l s))
  apply halves _ small ((bound_iff _ _).mp f j)
  have L : Region M (onBlock (stage U 0 j) a m) := blockR (stageR U 0 j) a m
  have K : Region M (stage B (S (S m)) j) := stageR B (S (S m)) j
  apply union_count (size_card v _) (size_card L _) (size_card K _)
    (slice_local L _) (slice_local K _)
  rintro _ ⟨x,rfl,p⟩
  exact (y x p).imp (fun t => ⟨x,rfl,p.1,t⟩) (fun t => ⟨x,rfl,t⟩)

theorem limsup_from_subsets (ad : AD M) {F : N M → Real M → Prop} (d : Region M P)
    (p : NearFull P w) (f : ChoiceDef M F) (t : ∀ i, ∃ L, Region M L ∧ Large w L ∧ ∀ x, L x → F i x) :
    ∃ x, P x ∧ ∀ i, ∃ j, i ≤ j ∧ F j x := by
  let J := fun i x => P x → ∀ j, i ≤ j → ¬ F j x
  have v : ChoiceDef M J := by
    intro Γ C I X i x
    apply D.imp (d x)
    apply D.allN
    let j := Num.norm (IU823FO.V.last C)
    exact (i.up.le j).imp (f j x.up).neg
  have u : nested J := fun l _ h r j k => h r j (ll l k)
  apply byContradiction
  intro neg
  have cover (x) : ∃ i, J i x := by
    by_cases a : P x
    · obtain ⟨i,h⟩ := not_forall.mp (fun g => neg ⟨x,a,g⟩)
      exact ⟨i,fun _ j l q => h ⟨j,l,q⟩⟩
    exact ⟨0,fun b => (a b).elim⟩
  obtain ⟨i,h⟩ := eventual_all ad v u cover (S (S (lo w)))
  obtain ⟨L,l,a,b⟩ := t i
  exact large_not_thin p l a (h.sub fun x q r => r q.1 i (refl _) (b x q.2))

theorem limsup_hits (ad : AD M) {F : N M → Real M → Prop} (d : Region M P)
    (p : NearFull P w) (f : ChoiceDef M F) (t : ∀ i, Large w (F i)) :
    ∃ x, P x ∧ ∀ i, ∃ j, i ≤ j ∧ F j x :=
  limsup_from_subsets ad d p f (fun i => ⟨F i,fun x => f (Num.const i) x,t i,fun _ => id⟩)

end LeastPred.Internal
