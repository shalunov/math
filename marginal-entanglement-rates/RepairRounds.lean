module

public import RepairCell

@[expose] public section

/-! The recorded branches of a round of disjoint repairs never create defects.
Every surviving defect collided with another defect in its old color class. -/
open Finset
noncomputable section
namespace Marginal
variable {A H B : Type} [Fintype A] [DecidableEq A] [Fintype H] [DecidableEq H] [Zero H]
 [Fintype B] [DecidableEq B]

/-- A finite program assembled from the exact search-and-reset primitives.
Cost counts query depth times a bound on address size, rather than wall time.
The construction does not ask for a measurement of the defect set. -/
inductive Builds : ℕ → Program (A → H) → Prop where
  | idle : Builds 0 (Program.idle _)
  | block (S : Finset A) : Builds (cost S.card) (patch S)
  | seq {a b} {P Q : Program (A → H)} :
      Builds a P → Builds b Q → Builds (a+b) (P.thenDo Q)

lemma round_subset (H : Type) [Fintype H] [DecidableEq H] [Zero H]
    (f : A → B) (U : Finset B) :
    ∃ P : Program (A → H), Builds (∑ b ∈ U, cost (cell f b).card) P ∧
    ∀ x b, P.amp b x ≠ 0 →
      defects (P.move b x) ⊆ defects x ∧
      ∀ i ∈ defects (P.move b x), f i ∈ U → i ∈ crowded f (defects x) := by
  induction U using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact ⟨_,Builds.idle,fun _ _ _ => ⟨Subset.rfl,fun _ _ h => False.elim (notMem_empty _ h)⟩⟩
  | @insert a U ha ih =>
    obtain ⟨P,hP,hprev⟩ := ih
    rw [sum_insert ha,add_comm]
    refine ⟨_,.seq hP (.block (cell f a)),?_⟩
    intro x b hb
    obtain ⟨c,d⟩ := b
    let y := P.move c x
    change P.amp c x * (patch (cell f a)).amp d y ≠ 0 at hb
    obtain ⟨h₁,h₂⟩ := hprev x c (left_ne_zero_of_mul hb)
    have h₃ := patch_preserves (cell f a) y d
    refine ⟨Subset.trans h₃ h₁,?_⟩
    intro i hi hu
    rcases mem_insert.mp hu with e|hu
    · have hi' : i ∈ cell f a := mem_filter.mpr ⟨mem_univ _,e⟩
      obtain ⟨j,hj,hij,hmark⟩ :=
        patch_survival _ y d (right_ne_zero_of_mul hb) i hi' hi
      exact mem_filter.mpr ⟨h₁ (h₃ hi), j, h₁ hmark, hij,
        e.trans (mem_filter.mp hj).2.symm⟩
    · exact h₂ i (h₃ hi) hu

lemma round_program (H : Type) [Fintype H] [DecidableEq H] [Zero H] (f : A → B) :
    ∃ P : Program (A → H), Builds (roundCost f) P ∧
    ∀ x b, P.amp b x ≠ 0 → defects (P.move b x) ⊆ crowded f (defects x) := by
  obtain ⟨P,hP,hprev⟩ := round_subset H f univ
  exact ⟨P,hP,fun x b hb i hi => (hprev x b hb).2 i hi (mem_univ _)⟩

#print axioms round_program
end Marginal
end
