import Lipecki.Events
open Lipecki
#check Lipecki.coord_limit
#print axioms Lipecki.coord_limit
#check Lipecki.closed_stone
#print axioms Lipecki.closed_stone
#check Lipecki.proj_surj
#print axioms Lipecki.proj_surj
#check Lipecki.unique_fiber
#print axioms Lipecki.unique_fiber
#check Lipecki.atom_subseq
#print axioms Lipecki.atom_subseq
#check Lipecki.no_section
#print axioms Lipecki.no_section
#check Lipecki.trace_X
#print axioms Lipecki.trace_X
#check Lipecki.trace_S
#print axioms Lipecki.trace_S
#check Lipecki.large_iff
#print axioms Lipecki.large_iff
#check Lipecki.proper
#print axioms Lipecki.proper
#check Lipecki.stone_X
#print axioms Lipecki.stone_X
#check Lipecki.stone_S
#print axioms Lipecki.stone_S
#check Lipecki.inclusion_stone
#print axioms Lipecki.inclusion_stone
#check Lipecki.even_trace
#print axioms Lipecki.even_trace
#check Lipecki.dirac_limit
#print axioms Lipecki.dirac_limit
#check Lipecki.point_lift_iff
#print axioms Lipecki.point_lift_iff
#check Lipecki.no_convergent_lifts
#print axioms Lipecki.no_convergent_lifts
#check Lipecki.no_simultaneous
#print axioms Lipecki.no_simultaneous
#check Lipecki.lipecki_negative
#print axioms Lipecki.lipecki_negative
#check Lipecki.no_nonlinear
#print axioms Lipecki.no_nonlinear
#check Lipecki.push_extreme
#print axioms Lipecki.push_extreme
#check Lipecki.base_event
#print axioms Lipecki.base_event
#check Lipecki.conditional_lift
#print axioms Lipecki.conditional_lift
#check Lipecki.extreme_indicator
#print axioms Lipecki.extreme_indicator
#check Lipecki.extreme_point
#print axioms Lipecki.extreme_point
#check Lipecki.base_identified
#print axioms Lipecki.base_identified
#check Lipecki.section_of_extreme_dirac
#print axioms Lipecki.section_of_extreme_dirac
#check Lipecki.section_criterion
#print axioms Lipecki.section_criterion
#check Lipecki.after_prop_4_6
#print axioms Lipecki.after_prop_4_6
#check Lipecki.Signed.signed_extension
#print axioms Lipecki.Signed.signed_extension
#check Lipecki.Signed.correction
#print axioms Lipecki.Signed.correction
#check Lipecki.Signed.fails_positive
#print axioms Lipecki.Signed.fails_positive
#check Lipecki.small_additive
#print axioms Lipecki.small_additive
#check Lipecki.large_additive
#print axioms Lipecki.large_additive
#check Lipecki.agrees_iff
#print axioms Lipecki.agrees_iff
#check Lipecki.even_event
#print axioms Lipecki.even_event
#check Lipecki.no_even_limit
#print axioms Lipecki.no_even_limit
#check Lipecki.literal_answer
#print axioms Lipecki.literal_answer
#print Lipecki.Charge
#print Lipecki.Positive
#print Lipecki.IsLift
#print Lipecki.ExtremeLift
#print Lipecki.Agrees
#print Lipecki.small
#print Lipecki.large
#print Lipecki.evens
#print Lipecki.coord
#print Lipecki.baseSet
#print Lipecki.stoneSet
#synth CompactSpace Lipecki.X
#synth CompactSpace Lipecki.S
#synth ZeroDimensionalSpace Lipecki.X
#synth ZeroDimensionalSpace Lipecki.S
example : ¬∃ T : Lipecki.Charge X →L[ℝ] Lipecki.Charge S,
    ∀ μ, Lipecki.Positive μ → Lipecki.Positive (T μ) ∧
    ∀ A : ↥small, event stone_S (T μ) ⟨A.1,inclusion A.2⟩ = event stone_X μ A :=
  Lipecki.literal_answer
