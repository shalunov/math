import IUAll1081

open IU1081 IUActualGroundForcing
open InvariantsUniversality.JPCube (Cantor)
set_option pp.proofs false
#print parts1081
#print fixedZFC1081
#eval parts1081.map List.length
#eval fixedZFC1081.length
#print IUActualGroundForcing.Membership.Formula.Realize
#print Models
#print InternalForcing
#print Generic
#print extension
#print GroundPower
#print GroundTable
#print readTable
#print IU1081.CBER
#print Generics
#print IU1081.E
#print Reduces
#print WeaklyUniversal
#print turing
#print Successor
#print Inj
#print CodedType
#print Row
#print IU1082.Counted
#print IU1082.Enumerates
#print IU1082.Counted.bits
#print IU1082.Counted.RecursionGraph
#print IU1081.fixedZFC1081_closed
#print IU1081.omitted
#print IU1081.no_turing_reduction
#print IU1081.new_rand_all
#print IU1081.new_rand_all_countable
#print IU1081.section_10_8_1
#check @IU1081.fixedZFC1081_closed
#check @IU1081.square_of_sentences
#check @IU1081.hartogs_of_sentences
#check @IU1081.chain_condition
#check @IU1081.decisions
#check @IU1081.blocks
#check @IU1081.antichain_bound
#check @IU1081.preserved
#check @IU1081.code_omission
#check @IU1081.omitted
#check @IU1081.finite_case
#check @IU1081.countable_tables
#check @IU1081.countable_readers
#check @IU1081.successful
#check @IU1081.Physical.parameters
#check @IU1081.Physical.internal
#check @IU1081.reduction_hits
#check @IU1081.extension_ops
#check @IU1081.collapse_ops
#check @IU1081.no_turing_reduction
#check @IU1081.new_rand_all
#check @IU1081.new_rand_all_countable
#check @IU1081.section_10_8_1

#check (id (α :=
    ∀ (M : ZFSet.{0}) (P : InternalForcing M),
    M.IsTransitive → (∀ σ ∈ fixedZFC1081, σ.Realize M []) →
    (Countable (↥M) → ¬ ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X] (R : CBER X),
      ∃ f : X → {G : Set P.Conditions // Generic P G}, Measurable f ∧
        (∀ G, {x : X | f x = G}.Countable) ∧
        ∀ x y, R.rel x y → extension P (f x).val = extension P (f y).val) ∧
    (Countable {z : ZFSet.{0} // z ∈ M ∧ z ⊆ P.carrier} →
      ¬ ∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X] (R : CBER X),
      ∃ f : X → {G : Set P.Conditions // Generic P G}, Measurable f ∧
        (∀ G, {x : X | f x = G}.Countable) ∧
        ∀ x y, R.rel x y → extension P (f x).val = extension P (f y).val)) @section_10_8_1)
#print axioms IU1081.fixedZFC1081_closed
#print axioms IU1081.square_of_sentences
#print axioms IU1081.hartogs_of_sentences
#print axioms IU1081.chain_condition
#print axioms IU1081.decisions
#print axioms IU1081.blocks
#print axioms IU1081.antichain_bound
#print axioms IU1081.preserved
#print axioms IU1081.code_omission
#print axioms IU1081.omitted
#print axioms IU1081.finite_case
#print axioms IU1081.countable_tables
#print axioms IU1081.countable_readers
#print axioms IU1081.successful
#print axioms IU1081.Physical.parameters
#print axioms IU1081.Physical.internal
#print axioms IU1081.reduction_hits
#print axioms IU1081.extension_ops
#print axioms IU1081.collapse_ops
#print axioms IU1081.no_turing_reduction
#print axioms IU1081.new_rand_all
#print axioms IU1081.new_rand_all_countable
#print axioms IU1081.section_10_8_1
#print axioms IUActualGroundForcing.same_extension_reader
#print axioms IUActualGroundForcing.ground_atomic_mem
#print axioms IUActualGroundForcing.ground_table
#print axioms IU1071Corrected.printed_finite_readout_10_7_1
#print axioms IU1082.Conventional.bounded_ground
#print axioms IU1082.Conventional.extension_bounded
#print axioms IU1082.Conventional.collapse_of_sentences
#print axioms IU1082.Counted.RecursionGraph.eq
#print axioms IU1082.Counted.collapsed_enumerates
