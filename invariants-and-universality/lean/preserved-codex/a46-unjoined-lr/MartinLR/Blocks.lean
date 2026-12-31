import MartinLR.Subclass
import RR.ModelSigma
import RR.ModelStage
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR
open Classical Computes RR.Internal FirstJump.Minima.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {Γ : Type u} {C : Ctx M Γ} {o a b c f : Fn M}
variable {x y A B U V W r s K : Real M} {i j k l n m d w v : N M}

namespace Blocks
open Listing.Lottery Consumer IU8114.Exit

theorem recover (h : m ≤ n) : plus m (cut n m) = n := by
  obtain ⟨k,rfl⟩ := apart h
  rw [Exit.cut_plus]

theorem pow_add (m n : N M) : pow (plus m n) = stretch (pow m) n := stretch_assoc _ _ _

theorem scaled_cut (p : m ≤ n) : stretch (pow (cut n m)) m = pow n := by
  rw [←pow_add,comm,recover p]

theorem shift_le (h : i ≤ j) (a : N M) : stretch a i ≤ stretch a j := by
  obtain ⟨t,rfl⟩ := apart h
  apply D.ind (r:=fun k => stretch a i ≤ stretch a (plus i k)) _ _ _ t
  · exact (Num.const _).le (stretchD (Num.const _) ((Num.const _).add (Num.norm (IU823FO.V.root M))))
  · rw [p0];exact refl _
  intro k h
  rw [ps,stretch_s]
  exact ll h (leP _ _)

theorem size_ext {P Q : Real M → Prop} (h : ∀ x, P x ↔ Q x) (n : N M) :
    size P n = size Q n := by rw [show P = Q from funext fun x => propext (h x)]

theorem size_none {P : Real M → Prop} (h : ∀ x, ¬P x) (n : N M) : size P n = 0 :=
  (Card.zero (P:=slice P n) (fun _ ⟨_,_,a⟩ => h _ a)).value

theorem size_all (M : Model.{u}) (n : N M) :
    size (fun _ : Real M => True) n = pow n := by
  rw [size,show slice (fun _ : Real M => True) n = Level n by
    funext w; simp [slice,Level]]
  exact (level_count _).value

theorem size_union {P Q T : Real M → Prop} (p : Region M P) (q : Region M Q) (r : Region M T)
    (h : ∀ x, T x → P x ∨ Q x) (n : N M) :
    size T n ≤ plus (size P n) (size Q n) := by
  apply union_count (size_card r _) (size_card p _) (size_card q _)
    (slice_local p _) (slice_local q _)
  rintro _ ⟨x,rfl,g⟩
  exact (h _ g).imp (fun a => ⟨_,rfl,a⟩) (fun a => ⟨_,rfl,a⟩)

theorem size_pos {P : Real M → Prop} (p : Region M P) (h : P x) (n : N M) :
    (1 : N M) ≤ size P n := by
  apply (Card.one (P:=fun a => a = Cyl x n) (fun _ => Iff.rfl)).subset (size_card p _)
  exact fun _ e => ⟨_,e,h⟩

/-- Move an inequality from an open set to any contained clopen stage. -/
theorem clopen_le {P : Real M → Prop} (p : Region M P) (t : Local n P)
    (h : ∀ r, P r → OpenAt U j r) (b : ∀ m, stretch (charge U j m) k ≤ stretch (pow m) d) :
    stretch (size P n) k ≤ stretch (pow n) d := by
  let T := fun m x => n ≤ m ∧ (P x → stage U j m x)
  have g : ChoiceDef M T := fun m x => ((Num.const _).le m).and
    ((p x).imp (stageD (RV.const _) (Num.const _) m x))
  have l (m) : Local m (T m) := fun _ _ a e => ⟨e.1,fun z =>
    stageL U j m _ _ a (e.2 (t _ _ (fun i u => (a i (tll u e.1)).symm) z))⟩
  have z (x) : ∃ m, T m x := by
    by_cases e : P x
    · obtain ⟨m,y⟩ := (covered _ _ _).mp (h _ e)
      exact ⟨plus n m,leP _ _,fun _ => stage_mono (leQ _ _) _ y⟩
    exact ⟨n,refl _,fun a => (e a).elim⟩
  obtain ⟨m,e⟩ := bounded_stage g l
    (fun _ _ a _ b => ⟨ll b.1 a,fun q => stage_mono a _ (b.2 q)⟩) z
  obtain ⟨a,rfl⟩ := apart (e U).1
  have g := size_mono p (stageR U j (plus n a)) (plus n a) (fun x => (e x).2)
  rw [size_scale p t] at g
  have v := ll (stretch_mono k g) (b (plus n a))
  rw [stretch_swap _ a k,pow_add,stretch_swap _ a d] at v
  exact cancel_stretch v

theorem normal_budget (v : Budget U) (u : ∀ j x, OpenAt V j x → OpenAt U j x) :
    Budget V := by
  intro j n
  have z := clopen_le (k:=S j) (d:=0) (stageR V j n) (stageL V j n)
    (fun r p => u j r (stage_open _ p)) (fun m => by rw [stretch_zero];exact v _ m)
  rw [stretch_zero] at z
  exact z

theorem lower {P : Real M → Prop} (p : Region M P) (t : Local n P)
    (h : ∀ r, ¬OpenAt U 0 r → P r) (b : Positive U d) :
    pow n ≤ stretch (size P n) d := by
  let T := fun m x => n ≤ m ∧ (P x ∨ stage U 0 m x)
  have g : ChoiceDef M T := fun m x => ((Num.const _).le m).and
    ((p x).or (stageD (RV.const _) (Num.const _) m x))
  have l (m) : Local m (T m) := fun _ _ a e => ⟨e.1,
    e.2.imp (t _ _ (a.mono e.1)) (stageL _ _ _ _ _ a)⟩
  have z (x) : ∃ m, T m x := by
    by_cases e : OpenAt U 0 x
    · obtain ⟨m,y⟩ := (covered _ _ _).mp e
      exact ⟨plus n m,leP _ _,.inr (stage_mono (leQ _ _) _ y)⟩
    exact ⟨n,refl _,.inl (h _ e)⟩
  obtain ⟨m,e⟩ := bounded_stage g l
    (fun _ _ a _ b => ⟨ll b.1 a,b.2.imp id (stage_mono a _)⟩) z
  obtain ⟨a,rfl⟩ := apart (e U).1
  have g := size_mono (leftR U (plus n a)) p (plus n a) (fun x t => (e x).2.resolve_right t)
  rw [size_scale p t] at g
  have v := ll (b _) (stretch_mono d g)
  rw [pow_add,stretch_swap _ a d] at v
  exact cancel_stretch v

/-- Events use the first lo i bits of the interval [tri i, tri (i+1)). -/
def ZeroBlock (i : N M) (x : Real M) := ∀ j, j < lo i → bit x (plus (tri i) j) = 0

theorem blockD {u : Γ → N M} {X : Γ → Real M} (a : Num C u) (x : RV C X) :
    D C (fun z => ZeroBlock (u z) (X z)) := by
  apply D.allN
  let j := Num.norm (IU823FO.V.last C)
  exact (j.lt a.up.lo).imp ((bitD x.up (a.up.tri.add j)).eq (Num.const _))

theorem blockL (i : N M) : Local (plus (tri i) (lo i)) (ZeroBlock i) := by
  intro x y a b j t
  exact (a _ (strictR _ t)).symm.trans (b j t)

theorem fits (i : N M) : plus (tri i) (lo i) ≤ tri (S i) := by
  rw [ts];exact sum_mono (refl _) (ll (lo_le _) (.inr (next _)))

theorem triPC (p : Computes o a) : Computes o (fun i => tri (a i)) :=
  (p.pair (kon 0)).cong fun _ => by simp [cp]

theorem blockPC (p : Computes o a) (q : Computes o b) :
    Check o (fun z => ZeroBlock (a z) (sample (b z))) :=
  checkEvery (T:=fun z j => bit (sample (b z)) (plus (tri (a z)) j) = 0)
    (Check.eq (samplePC (q.ap ident.left) (((triPC p).ap ident.left).add ident.right))
      (kon 0)) p.left

def blank (M : Model.{u}) := tape (fun _ : N M => (0 : N M))

theorem blankBit (j : N M) : bit (blank M) j = 0 :=
  ((inside_const (0:N M)).bit_tape j).trans b0

/-- Exact conditional count at the end of a block, including when lo i is zero. -/
theorem independent {P : Real M → Prop} (p : Region M P) (l : Local (tri i) P) :
    size (fun x => P x ∧ ZeroBlock i x) (plus (tri i) (lo i)) = size P (tri i) := by
  let t := fun w => Cyl (paste (sample w) (blank M) (tri i)) (plus (tri i) (lo i))
  have d : Inside t := graph_exists (cylD
    (pasteD (sampleD (Num.norm (IU823FO.V.root M))) (RV.const _) _) (Num.const _))
  have preEq (w : N M) : Cyl (paste (sample w) (blank M) (tri i)) (tri i) =
      Cyl (sample w) (tri i) := (cyl_eq (paste_prefix _ _ _)).symm
  have zeros (w : N M) : ZeroBlock i (paste (sample w) (blank M) (tri i)) := by
    intro j _
    rw [paste_bit,ite_eq_right (nlt (leP _ _)),blankBit]
  apply Card.value
  apply (size_card p _).map d
  · intro u v a b h
    have e := agreeCyl (a:=paste (sample u) (blank M) (tri i))
      (b:=paste (sample v) (blank M) (tri i)) (n:=plus (tri i) (lo i))
      (by rw [show Cyl _ _ = _ from h];exact own _ _)
    have g := cyl_eq (e.mono (leP _ _))
    rw [preEq,preEq] at g
    exact ((level_iff _ _).mp ⟨_,a.choose_spec.1⟩).trans
      (g.trans ((level_iff _ _).mp ⟨_,b.choose_spec.1⟩).symm)
  intro w
  constructor
  · rintro ⟨r,rfl,h,z⟩
    refine ⟨_,⟨r,rfl,h⟩,cyl_eq ?_⟩
    intro j a
    rcases split_sum _ _ _ a with q|⟨k,q,rfl⟩
    · rw [paste_bit,ite_eq_left q]
      exact (agreeCyl (sample_mem _) _ q).symm
    exact (zeros _ _ q).trans (z _ q).symm
  rintro ⟨w,a,rfl⟩
  exact ⟨_,rfl,l _ _ (paste_prefix _ _ _) ((slice_iff l _).mp a).2,zeros _⟩

theorem blockSize (h : tri (S i) ≤ n) :
    size (ZeroBlock i) n = pow (cut n (lo i)) := by
  have z := independent (i:=i) (P:=fun _ => True) (fun _ => ((Num.const (0:N M)).eq (Num.const 0)).congr (fun _ => iff_true_intro rfl)) (fun _ _ _ => id)
  simp only [true_and,size_all] at z
  obtain ⟨b,rfl⟩ := apart (ll (fits _) h)
  rw [size_scale (fun a => blockD (Num.const i) a) (blockL i),z,←pow_add,
    comm (tri i) (lo i),add_assoc,Exit.cut_plus]

end Blocks
end MartinLR
