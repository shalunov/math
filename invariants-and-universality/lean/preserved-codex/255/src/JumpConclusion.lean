import JumpLower
import JumpPrime

open Set Filter Function TopologicalSpace MeasureTheory
open scoped Topology
open InvariantsUniversality.LeastSupports.IdealField

namespace InvariantsUniversality.LeastSupports.IdealJumpPortable

/-- The size criterion is already necessary for ordinary hits.
Its positive direction gives recurrence for every chosen point. -/
def Conclusions (L : Type) [Countable L] : Prop :=
  (∀ m : ℕ → ℕ, (∀ n, 1 ≤ m n) →
    (Tendsto m atTop atTop ↔ BoundedChoice L m) ∧
    (Tendsto m atTop atTop → RecurrentChoice L m)) ∧
  Common L ∧ Prime L

theorem conclusions_of_columns {L : Type} [Countable L] [Nonempty L]
    {J : Set ℕ} (hJ : J = {0} ∨ J = univ) (e : J ≃ L) : Conclusions L := by
  have h : RecurrentChoice L (fun n => n+1) :=
    recurrent hJ e (fun _ => Nat.succ_pos _) (tendsto_add_atTop_nat 1)
  refine ⟨fun m hm => ⟨⟨?_,necessary⟩,recurrent hJ e hm⟩,invariant_common h,prime h⟩
  intro htop F
  obtain ⟨r,hr,D,hD,_⟩ := recurrent hJ e hm htop F
  exact ⟨r,hr,D,hD⟩

/-- Corollary 2.5.5, ls:idealjump. OneColumn is the original
subtype of {0}. In the second case the column labels are naturals. -/
theorem printed_2_5_5 : Conclusions OneColumn ∧ Conclusions ℕ := by
  let _ : Nonempty OneColumn := ⟨⟨0,mem_singleton 0⟩⟩
  exact ⟨conclusions_of_columns (J := {0}) (Or.inl rfl) (Equiv.refl OneColumn),
    conclusions_of_columns (J := univ) (Or.inr rfl) (Equiv.Set.univ ℕ)⟩

#print axioms printed_2_5_5

end InvariantsUniversality.LeastSupports.IdealJumpPortable
