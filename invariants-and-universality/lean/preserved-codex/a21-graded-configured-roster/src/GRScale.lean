import GRFiber

/-! Fibers over arbitrary prefixes in the concrete row carrier.
The scale example uses positional expansion on the numerical roster. -/
noncomputable section
open Equiv Function
namespace ToralAbC.Nested.Graded

variable {X : Type} {b d t u : ℕ}

namespace Roster
variable (R : Roster X b d)

def rowFiber (h : t ≤ d) (q : R.Level h) :
    {x : X // R.project h x = q} ≃ R.Fiber h le_rfl q where
  toFun x := ⟨R.project le_rfl x.val,(R.truncate_project h le_rfl x.val).trans x.property⟩
  invFun y := ⟨R.terminal y.val,by
    have he : R.project le_rfl (R.terminal y.val) = y.val := by
      apply R.terminal.injective
      exact R.terminal_project _
    rw [← R.truncate_project h le_rfl,he]
    exact y.property⟩
  left_inv x := Subtype.ext (R.terminal_project x.val)
  right_inv y := by
    apply Subtype.ext
    apply R.terminal.injective
    exact R.terminal_project _

theorem row_count (h : t ≤ d) (q : R.Level h) :
    Nat.card {x : X // R.project h x = q} = b^(d-t) :=
  (Nat.card_congr (R.rowFiber h q)).trans (R.fiber_card h le_rfl q)

/-- All indices in this statement belong to the very same finite roster. -/
def Counts : Prop :=
  (∀ t (h : t ≤ d), Surjective (R.classify h) ∧ Nat.card (R.Level h) = b^t ∧
    ∀ q : R.Level h, Nat.card {x : X // R.project h x = q} = b^(d-t)) ∧
  (∀ t u (h : t ≤ u) (k : u ≤ d), Surjective (R.truncate h k) ∧
    ∀ q, Nat.card (R.Fiber h k q) = b^(u-t)) ∧
  (∀ t (k : t+1 ≤ d) q, Nat.card (R.Fiber (Nat.le_succ t) k q) = b)

theorem counts : R.Counts :=
  ⟨fun _ h => ⟨R.classify_onto h,R.level_card h,R.row_count h⟩,
   fun _ _ h k => ⟨R.truncate_onto h k,R.fiber_card h k⟩,fun _ k => R.adjacent_card k⟩

end Roster

def numerical (n r : ℕ) : Roster (Fin (Scale.rows n r)) (Scale.size n) (r+1) :=
  ⟨pow_pos (by decide : 0 < (2:ℕ)) _,finFunctionFinEquiv.symm⟩

theorem scale_counts (n r : ℕ) : (numerical n r).Counts := (numerical n r).counts

theorem scale_adjacent (n r t : ℕ) (k : t+1 ≤ r+1) (q) :
    Nat.card ((numerical n r).Fiber (Nat.le_succ t) k q) = 2^(4*Scale.E n) :=
  (numerical n r).adjacent_card k q

theorem scale_digit (n r : ℕ) (x : Fin (Scale.rows n r)) (i : Fin (r+1)) :
    ((numerical n r).code x i).val = x.val / (Scale.size n)^i.val % Scale.size n := rfl

end ToralAbC.Nested.Graded
