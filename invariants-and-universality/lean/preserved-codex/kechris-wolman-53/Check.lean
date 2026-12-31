import KW53.Problem

open Set Filter MeasureTheory
open InvariantsUniversality.JPCube
open InvariantsUniversality.Chapter8.ClassHitTests
open InvariantsUniversality.KechrisWolman

#print E0
#print E1
#print Q
#print P
#print InvariantList
#print HasChoice
#print InvariantField
#print core
#print rawXor

#check fairHaar_translate
#check BaireMeasurableSet.eventually_eventually_swap
#check Measure.ae_ae_comm
#check Q_iff
#check E1_equivalence
#check E1_borel
#check dense_null_Gδ_exists
#check P_conull
#check P_compl_residual
#check list_ae_avoids
#check list_residual_hits
#check no_choice_P
#check no_choice_compl
#check problem_5_3
#check problem_5_3_full
#check E1_large_section_counterexamples

/- Direct client stated in terms of the two spaces and the formulas of §1.4 and Problem 5.3.
There is no assumption of invariance of any individual slot. -/
example (B : Set (ℕ → Bool)) (hd : Dense B) (hg : IsGδ B) (hn : fairHaar B = 0) :
    let hits := fun (r y : ℕ → Bool) =>
      ∀ t : ℕ → Bool, (∃ k : ℕ, ∀ j ≥ k, t j = r j) →
        (fun j => if t j then !(y j) else y j) ∈ B
    let test := fun (x : ℕ → ℕ → Bool) (y : ℕ → Bool) =>
      ∃ m : ℕ, ∀ n ≥ m, ¬ hits (x n) y
    let same := fun (f : (ℕ → ℕ → Bool) → ℕ → ℕ → Bool) =>
      ∀ x x', (∃ m : ℕ, ∀ n ≥ m, x n = x' n) → range (f x) = range (f x')
    (¬ ∃ f : (ℕ → ℕ → Bool) → ℕ → ℕ → Bool,
      Measurable f ∧ (∀ x n, test x (f x n)) ∧ same f) ∧
    (¬ ∃ f : (ℕ → ℕ → Bool) → ℕ → ℕ → Bool,
      Measurable f ∧ (∀ x n, ¬ test x (f x n)) ∧ same f) :=
  problem_5_3 B hd hg hn

#print axioms fairHaar_translate
#print axioms rawXor_homeomorph
#print axioms BaireMeasurableSet.eventually_eventually_swap
#print axioms Measure.ae_ae_comm
#print axioms E1_equivalence
#print axioms E1_borel
#print axioms E0_iff_flip
#print axioms Q_iff
#print axioms core_borel
#print axioms core_null
#print axioms core_residual
#print axioms P_borel
#print axioms P_invariant
#print axioms P_conull
#print axioms P_compl_residual
#print axioms dense_null_Gδ_exists
#print axioms shift_E1
#print axioms shift_sum
#print axioms list_ae_avoids
#print axioms list_residual_hits
#print axioms no_choice_P
#print axioms no_choice_compl
#print axioms problem_5_3
#print axioms problem_5_3_full
#print axioms E1_large_section_counterexamples
