import MartinLR.Transfer.Conflicts
import MartinLR.Transfer.Rates

/-! Pruned lists and the actual unique-prefix propagation. Zero
denotes an invalid parent. A legitimate prefix w has code S w. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Rounding
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

open Counting
namespace Spacing
variable {L : Fn M} {Y : N M → N M → Real M} {V : N M → N M → Prop}
  {n j k a h w p z u i t r : N M} {D : Real M}

def parent (L : Fn M) (D : Real M) (i : N M) := S (Cyl D (L i))

def pending (L : Fn M) (Y : N M → N M → Real M) (V : N M → N M → Prop)
    (h a p u s : N M) := s<h ∧ V a s ∧ parent L (Y a s) p=u

def advance (L : Fn M) (Y : N M → N M → Real M) (V : N M → N M → Prop)
    (h a p z u : N M) :=
  let P := pending L Y V h a p u
  let v := parent L (Y a (minim P)) z
  if (∃ s, P s) ∧ (∀ s, P s → parent L (Y a s) z = v) then v else 0

def Listed (L : Fn M) (Y : N M → N M → Real M) (V : N M → N M → Prop)
    (D : Real M) (h i : N M) := ∃ s, s<h ∧ V i s ∧ Agree D (Y i s) (L i)

def Pruned (L : Fn M) (Y : N M → N M → Real M) (V : N M → N M → Prop) (h : N M) :=
  ∀ i s, s<h → V i s → ∀ j, j≤i → Listed L Y V (Y i s) h j

theorem smaller (order : ∀ i j, i≤j → L i≤L j) (v : Pruned L Y V h)
    (u : Listed L Y V D h n) (a : i≤n) : Listed L Y V D h i := by
  obtain ⟨s,q,w,r⟩ := u
  obtain ⟨j,b,c,e⟩ := v _ _ q w _ a
  exact ⟨j,b,c,fun t l => ((r.mono (order _ _ a)) t l).trans (e t l)⟩

theorem pendingD (y : Entries Y) (v : SeqDef M V) (L : Fn M) (h a p u : N M) :
    LocalPred M (pending L Y V h a p u) :=
  fun s => (s.lt (Num.const _)).and ((v (Num.const _) s).and
    ((cylD (y (Num.const _) s) (Num.const _)).s.eq (Num.const _)))

theorem advance_ok (y : Entries Y) (v : SeqDef M V)
    (yes : ∃ s, pending L Y V h a p u s)
    (one : ∀ s, pending L Y V h a p u s → parent L (Y a s) z=t) :
    advance L Y V h a p z u=t := by
  have q := one _ (min_spec (pendingD y v _ _ _ _ _) yes).1
  unfold advance
  dsimp only
  rw [q,ite_eq_left ⟨yes,one⟩]

theorem progress (y : Entries Y) (v : SeqDef M V) (order : ∀ i j, i≤j → L i≤L j)
    (pr : Pruned L Y V h) (last : Listed L Y V D h n)
    (safe : ¬Ambiguous L Y n h k w)
    (trial : j<k) (loc : a<n)
    (atIndex : S a = hi w + S j * (pow (lo w) + pow (lo w)))
    (prev : p + (pow (lo w)+pow (lo w)+pow (lo w)) = S a)
    (mid : z + pow (lo w) = S a) :
    advance L Y V h (S a) p z (parent L D p) = parent L D z := by
  have pc : p≤S a := prev ▸ leP p _
  have mc : z≤S a := mid ▸ leP z _
  have pa := order _ _ (ll pc (Sle.mpr loc))
  have ma := order _ _ (ll mc (Sle.mpr loc))
  obtain ⟨s,d,c,e⟩ := smaller order pr last (Sle.mpr loc)
  apply advance_ok y v
  · exact ⟨s,d,c,congrArg S (cyl_eq (e.mono (order _ _ pc))).symm⟩
  obtain ⟨r,g,_,f⟩ := last
  rintro m ⟨b,_,eq⟩
  have t : Agree D (Y (S a) m) (L p) := by
    have l : Cyl (Y (S a) m) (L p) = Cyl D (L p) := injS eq
    apply agreeCyl
    rw [←l]
    exact own _ _
  have l : Agree (Y n r) (Y (S a) m) (L p) :=
    fun i h => ((f.mono pa) i h).symm.trans (t i h)
  have q := unique safe trial loc g b (RR.Internal.Listing.Lottery.Shift.full_pair _).symm
    atIndex prev mid l
  exact congrArg S (cyl_eq (fun j a => (q j a).symm.trans ((f.mono ma) j a).symm))

end Spacing
end MartinLR.Transfer

