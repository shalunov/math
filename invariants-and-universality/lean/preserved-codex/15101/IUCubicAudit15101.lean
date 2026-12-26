import IUPrintedCubicTest15101
import IUCubicApplications15101

/-! Nominal downstream import and statement check for Theorem 15.10.1. -/
open IUCubic

universe u v w r
variable (K : Type u) [Field K] (L : Type v) [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] (h : ClassLEThree L)

example :
    (EmbedsOverGraph.{u,v,w,r} K L ↔
      ∀ χ : Module.Dual K (third K L),
        tensorT (canonicalSplit K L h).β (canonicalSplit K L h).τ χ ∈
          tensorJ (canonicalSplit K L h).β) ∧
    ((∀ χ : Module.Dual K (third K L),
        tensorT (canonicalSplit K L h).β (canonicalSplit K L h).τ χ ∈
          tensorJ (canonicalSplit K L h).β) → EmbedsOverGraphFinite.{u,v,w,r} K L) :=
  printed_cubic_test_15101 K L h

#check IUCubic.printed_cubic_test_15101
#print axioms IUCubic.classLEThree_iff
#print axioms IUCubic.derived_eq_lowerCentralSeries
#print axioms IUCubic.third_eq_lowerCentralSeries
#print axioms IUCubic.canonical_β
#print axioms IUCubic.canonical_τ
#print axioms IUCubic.canonical_T
#print axioms IUCubic.canonical_span_τ
#print axioms IUCubic.cyclic_mem
#print axioms IUCubic.tensorEval_injective
#print axioms IUCubic.tensorT_mem_iff
#print axioms IUCubic.GraphBasis.ofBrackets
#print axioms IUCubic.GraphBasis.bracket
#print axioms IUCubic.GraphBasis.missing
#print axioms IUCubic.GraphBasis.central
#print axioms IUCubic.GraphBasis.twoStep
#print axioms IUCubic.overGraph_iff
#print axioms IUCubic.Split.extend
#print axioms IUCubic.necessary
#print axioms IUCubic.exists_gadget
#print axioms IUCubic.sufficient
#print axioms IUCubic.test_of_embedding
#print axioms IUCubic.finite_of_test
#print axioms IUCubic.tensor_on_representatives
#print axioms IUCubic.any_host_test
#print axioms IUCubic.finite_graph_of_embedding
#print axioms IUCubic.printed_cubic_test_15101
