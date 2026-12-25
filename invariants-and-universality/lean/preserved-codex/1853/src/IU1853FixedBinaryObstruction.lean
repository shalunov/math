import IU1853BinaryGap
import IU1853CombReduction
import IU1853NonBorelTrees
import IU1853GeneratedClass

open Set Function MeasureTheory
open scoped Topology Cardinal

namespace InvariantsUniversality.Return.CountableSeparation

variable {N : Type*} [Countable N]

/-- Lines 729–761. A complete homogeneous subtree for the given
injection would read well-founded trees by a Borel set. -/
theorem printed_1853_no_homogeneous_gap {I : PrintedIdeal N} (hF : IsFrechet I)
    (ha : AnalyticSet (analyticIdealCodes I))
    (hb : AnalyticSet (analyticIdealCodes (polar I)))
    {u : BinNode → N} (hu : IsGapInjection I u) :
    ¬ ∃ φ, HomogeneousSubtree I u φ := by
  rintro ⟨φ,hh⟩
  obtain ⟨j,f,hc,_,hr⟩ := homogeneous_subtree_tree_reader hF hu hh
  have hmeas : MeasurableSet (analyticIdealCodes (gapSide I j)) := by
    obtain ⟨h₀,h₁⟩ := analytic_pair_borel I hF ha hb
    cases j
    · exact h₀
    · exact h₁
  exact wf_no_borel_reader (hmeas.preimage hc.measurable) (fun a ht => (hr a ht).symm)

/-- Assuming failure of separation, the actual pair gives a Borel
three-coloring of binary subsets which is not homogeneous on the
(0,1)-combs of any complete subtree. This is the precise obstruction
to which the quoted Ramsey theorem at lines 725–728 would apply. -/
theorem printed_1853_fixed_binary_obstruction (I : PrintedIdeal N)
    (hF : IsFrechet I) (ha : AnalyticSet (analyticIdealCodes I))
    (hb : AnalyticSet (analyticIdealCodes (polar I))) (hn : ¬ IsCountablySeparated I) :
    ∃ u : BinNode → N, IsGapInjection I u ∧
      @Measurable (BinNode → Bool) (Option Bool) _ ⊤
        (fun a => colorOfImage I (u '' bitSubset a)) ∧
      ¬ ∃ φ, HomogeneousSubtree I u φ := by
  obtain ⟨u,hu⟩ := printed_1853_binary_gap I hF ha hb hn
  exact ⟨u,hu,measurable_combColor_on_sets I hF ha hb u,
    printed_1853_no_homogeneous_gap hF ha hb hu⟩

#print axioms printed_1853_no_homogeneous_gap
#print axioms printed_1853_fixed_binary_obstruction

end InvariantsUniversality.Return.CountableSeparation
