import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Algebra.Group.End
import Mathlib.Basic.Countable.Defs
import Mathlib.Data.Nat.Pairing
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Lean.Elab.Tactic.Omega

noncomputable section
open Set Function MeasureTheory

namespace InvariantsUniversality.SmoothFiber9416

abbrev FreeTwo := FreeGroup (Fin 2)
abbrev FreeTwoNames := FreeTwo → Bool

def signedTwo (i : Fin 2) (b : Bool) : FreeTwo :=
  if b then FreeGroup.of i else (FreeGroup.of i)⁻¹

def freeTwoLeftInput (g : FreeTwo) (x : FreeTwoNames) : FreeTwoNames :=
  fun h => x (g * h)

/-- The orbit relation is the usual F₂ shift orbit relation. The input
uses g rather than g⁻¹; the existential group element removes this
choice of action notation. -/
def freeTwoShiftOrbit (x y : FreeTwoNames) : Prop :=
  ∃ g : FreeTwo, freeTwoLeftInput g x = y

theorem freeTwoNames_index_countable : Countable FreeTwo := by
  have h : Surjective (FreeGroup.mk : List (Fin 2 × Bool) → FreeTwo) := by
    rintro ⟨w⟩
    exact ⟨w, rfl⟩
  exact h.countable

theorem freeTwoShiftOrbit_equivalence : Equivalence freeTwoShiftOrbit := by
  constructor
  · intro x
    refine ⟨1, ?_⟩
    funext a
    simp only [freeTwoLeftInput, one_mul]
  · rintro x y ⟨g, rfl⟩
    refine ⟨g⁻¹, ?_⟩
    funext a
    simp only [freeTwoLeftInput, ← mul_assoc, mul_inv_cancel, one_mul]
  · rintro x y z ⟨g, rfl⟩ ⟨h, rfl⟩
    refine ⟨g*h, ?_⟩
    funext a
    simp only [freeTwoLeftInput, mul_assoc]

/-- Only an injective Borel label bank, not a Turing reduction or a
claim about the native action of any individual group element. -/
theorem exists_measurable_injective_freeTwo_label :
    ∃ ρ : FreeTwoNames → (ℕ → Bool), Measurable ρ ∧ Injective ρ := by
  let _ : Countable FreeTwo := freeTwoNames_index_countable
  obtain ⟨e,he⟩ := exists_surjective_nat FreeTwo
  refine ⟨fun x n => x (e n),measurable_pi_iff.mpr (fun n => measurable_pi_apply (e n)),?_⟩
  intro x y h
  funext k
  obtain ⟨n,rfl⟩ := he k
  exact congrFun h n

end InvariantsUniversality.SmoothFiber9416

#print axioms InvariantsUniversality.SmoothFiber9416.freeTwoShiftOrbit_equivalence
#print axioms InvariantsUniversality.SmoothFiber9416.exists_measurable_injective_freeTwo_label
