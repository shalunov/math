import IUFixed1082

open IUActualGroundForcing IU1082 IU1082.Conventional MeasureTheory
open InvariantsUniversality.JPCube (Cantor fairHaar)
set_option pp.proofs false

#print parts1082
#print fixedZFC1082
#eval parts1082.map List.length
#eval fixedZFC1082.length
#print IUActualGroundForcing.Membership.Formula.Realize
#print ModelsFixed
#print RandomRaw.carrier
#print RandomRaw.order
#print RandomRaw.Labels
#print RandomFragment.forcing
#print RandomFragment.stage
#print CTM.random
#print R
#print Weak
#print RandomModel.G
#print RandomModel.E
#print RandomModel.ext
#print RandomModel.InExt
#print SourceInclusion
#print FirstUncountable
#print Counted
#print Printed

set_option pp.proofs true
#check @IU1082.Conventional.fixedZFC1082_closed
#print IU1082.Conventional.fixedZFC1082_closed
#check @IU1082.Conventional.ctm_of_modelsFixed
set_option pp.proofs false in
#print IU1082.Conventional.ctm_of_modelsFixed
#check @IU1082.Conventional.new_rand_reals
#print IU1082.Conventional.new_rand_reals
#check @IU1082.Conventional.source_reals_fixed
#print IU1082.Conventional.source_reals_fixed
#check @IU1082.Conventional.no_weak_reduction_fixed
#print IU1082.Conventional.no_weak_reduction_fixed
#check @IU1082.Conventional.omega_one_inequality_fixed
#print IU1082.Conventional.omega_one_inequality_fixed

#check (id (α :=
    ∀ (N M : ZFSet.{0})
      (hN : Countable (↥N) ∧ N.IsTransitive ∧ ∀ σ ∈ fixedZFC1082, σ.Realize N [])
      (hM : Countable (↥M) ∧ M.IsTransitive ∧ ∀ σ ∈ fixedZFC1082, σ.Realize M []),
    let B := (ctm_of_modelsFixed hN).random
    let A := (ctm_of_modelsFixed hM).random
    (∀ f : R N → R M, Weak B A f →
      ∀ᵐ z ∂fairHaar, ∀ hz : z ∈ R N, ∀ b : Cantor, real b ∈ N →
        real b ∈ extension A.P (A.G (f ⟨z,hz⟩))) ∧
    (∀ b : Cantor, real b ∈ N → (∀ x ∈ R M, real b ∉ A.ext x) →
      ¬ ∃ f : R N → R M, Weak B A f) ∧
    ((∃ f : R N → R M, Weak B A f) →
      (∃ a b, FirstUncountable M a ∧ FirstUncountable N b) ∧
      ∀ a b, FirstUncountable M a → FirstUncountable N b → b ⊆ a ∧ b.rank ≤ a.rank)) @new_rand_reals)

#print axioms IU1082.Conventional.fixedZFC1082_closed
#print axioms IU1082.Conventional.ctm_of_modelsFixed
#print axioms IU1082.Conventional.new_rand_reals
#print axioms IU1082.Conventional.source_reals_fixed
#print axioms IU1082.Conventional.no_weak_reduction_fixed
#print axioms IU1082.Conventional.omega_one_inequality_fixed
#print axioms IU1082.Conventional.analytic_of_sentences
#print axioms IU1082.Conventional.raw_of_sentences
#print axioms IU1082.Conventional.bounded_ground
#print axioms IU1082.Conventional.Calculus.Setup.correct
#print axioms IU1082.Conventional.Mass.dominate
#print axioms IU1082.Conventional.omega_one_of_sentences
#print axioms IU1082.Conventional.recursive_of_sentences
#print axioms IU1082.Conventional.relative_of_sentences
#print axioms IU1082.Conventional.move_of_sentences
#print axioms IU1082.Conventional.decision_of_sentences
#print axioms IU1082.Conventional.entry_of_sentences
#print axioms IU1082.Conventional.extension_bounded
#print axioms IU1082.Conventional.finite_of_sentences
#print axioms IU1082.Conventional.collapse_of_sentences

#print axioms IU1082.section_10_8_2
#print axioms IU1082.source_reals
#print axioms IU1082.no_weak_reduction
#print axioms IU1082.omega_one_inequality
