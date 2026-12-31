import MartinLR.Transfer.FrameCounter

/-! No other processed group's child can appear in the middle
of the children of a retained interval. This is a fact about the
actual stack, not an extra condition on the observations. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 410000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid MartinLR.Hyp Schedule Schedule.Replay Schedule.Walk
open RR.Internal RR.Internal.Cubical RR.Internal.Listing.Lottery.Shift.Energy
namespace Visits
variable {K X w U Z X₀ Y A₀ Z₀ : Real M} {e i j z k t x v r : N M} {C : Course M} {a b f g o : Fn M}

variable (J : Journal C (join w X) e) (O : Observations Y)
variable {D D' T T' : Real M} {c m u : N M}

open Engine

variable {q l d z' : N M}

variable {β n w' : N M}

namespace Guard
variable {P Q : N M → Prop} {h p : N M} {I H : Γ → N M}

theorem parent_pass (r : Processed (Gone q i) t) (p : Processed P t)
    (w : ∀ u, i≤u → u≤j → P (cp q u)) :
    Processed (Gone q (S j)) t := by
  intro n h u
  let x := hi (lo (hi (back t n)))
  have y : lo x=q := u.1
  have l : i≤hi x := (total _ _).resolve_right (fun e => r n h ⟨y,e⟩)
  have b : hi x≤j := ltS.mp u.2
  have z := w _ l b
  rw [←y,full_pair] at z
  exact p n h z

theorem barrier {k' c' x' t' : N M} {a' : Fn M}
    (v : AtCall J k c x t) (s : Branches J k c x t a) (d : Active C c x i)
    (e : Active C c x j) (w : ∀ u, i≤u → u≤j → P (cp (lo x) u))
    (p : Processed P t') (b : Branches J k' c' x' t' a') (u : Active C c' x' h)
    (l : lo (a i)<lo (a' h)) (r : lo (a' h)<lo (a j)) :
    k=k' ∧ lo x=lo x' ∧ i≤h ∧ h≤j := by
  have y := (s i d).2
  have y' := (s j e).2
  have z := (b h u).2
  have root : k=k' := by
    obtain ⟨_,m⟩ := y.1
    obtain ⟨_,m'⟩ := y'.1
    obtain ⟨_,g⟩ := z.1
    rcases total k k' with (t|t)|t
    · exact t
    · exact (nlt (le_of_lt r) ((asVisit J m').before (asVisit J g) t)).elim
    exact (nlt (le_of_lt l) ((asVisit J g).before (asVisit J m) t)).elim
  subst k'
  have e₀ := gone J y z (s i d).1 l (initial C c (a i) (i:=i) (future J v))
  obtain ⟨no,k'⟩ := (child_processed _ _ _).mp e₀
  have bad : Gone (lo x) (S j) (cp (lo x') h) := by
    apply Classical.byContradiction
    intro x₀
    have f := (child_processed C c' (a' h)).mpr (And.intro x₀ (parent_pass k' p w))
    have a₀ := gone J z y' (IU823FO.trans (s i d).1 l) r f
    apply ((child_processed _ _ _).mp a₀).1
    rw [Gone,lo_cp,hi_cp]
    exact ⟨rfl,IU823FO.next _⟩
  simp only [Gone,lo_cp,hi_cp] at bad no
  exact ⟨rfl,bad.1.symm,(total _ _).resolve_right (fun t => no ⟨bad.1,t⟩),ltS.mp bad.2⟩

theorem reverse_siblings (v : AtCall J k c x t) (s : Branches J k c x t a)
    (d : Active C c x i) (e : Active C c x j) (l : i<j) :
    lo (a i)<lo (a j) := by
  rcases total (lo (a j)) (lo (a i)) with (u|u)|u
  · have h := node_id J (s i d).2
    have y := node_id J (s j e).2
    rw [u,h] at y
    have f := congrArg Walk.addr y
    rw [branchLeft,branchLeft] at f
    exact (ne_of_lt (Sle.mp (split_before _ _ _ _ l)) f).elim
  · have p := gone J (s j e).2 (s i d).2 (s j e).1 u
      (initial C c (a j) (i:=j) (future J v))
    apply False.elim
    apply ((child_processed _ _ _).mp p).1
    rw [Gone,lo_cp,hi_cp]
    exact ⟨rfl,l⟩
  exact u

end Guard
end Visits
end MartinLR.Transfer
