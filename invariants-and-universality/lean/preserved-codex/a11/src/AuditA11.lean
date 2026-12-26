import IUAppendixA11

/-! Import the original endpoint and check all three clauses together
with a single complete real-indexed family on the same carrier. -/
namespace IUA11
open Set MeasureTheory GH
set_option synthInstance.maxSize 4096

theorem full_number (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y] [Uncountable Y] :
    (Sigma12Complete (Target Y) ∧ ForestHardness Y 3 ∧ GeneralClause) ∧
    ∃ (U : Set Par) (e : Y ≃ᵐ Par × Shift.Vertex)
      (C : Par → Set (Par × Shift.Vertex)) (f : Par → Code),
      CompleteIndex U ∧ Reduction Shift.graph U e C f ∧
      (∀ t v, ((graph Y (f t)).neighborSet v).ncard ≤ 3) ∧
      (∀ t, Dim (graph Y (f t)) 1 ∨ ¬ ∃ d, Dim (graph Y (f t)) d) ∧
      U = f ⁻¹' Target Y :=
  ⟨appendix_A_1_1 Y,degree_three_family Y⟩

#print Sigma12
#print Code
#print Valid
#print Rule
#print Eval
#print read
#print graph
#print Good
#print Target
#print GH.Exhaust
#print GH.Borels
#print GH.Near
#print GH.F
#print GH.Bound
#print Dim
#print ASI
#print Phi
#print Pass
#print CompleteIndex
#print Sigma12Complete
#print ForestHardness
#print GeneralClause
#print Reduction
#print fibers
#print appendix_A_1_1
#print degree_three_family
#print full_number
#check Choice.hard
#check Shift.fixed_forest
#check fixed_forest_reduction
#check forest_reduction_on

#print axioms appendix_A_1_1
#print axioms general_clause
#print axioms nice_phi
#print axioms degree_three_family
#print axioms full_number
#print axioms Shift.no_three_colour
#print axioms Shift.fixed_forest
#print axioms Shift.uncountable
#print axioms codeExists
#print axioms sectionCodes
#print axioms AP.sections
#print axioms target_upper
#print axioms Choice.hard
#print axioms exists_completeIndex
#print axioms profile_codes
#print axioms phi_analytic
#print axioms forestDim
#print axioms dimASI
#print axioms selector_dim
#print axioms forest_reduction_on
#print axioms fixed_forest_reduction
end IUA11
