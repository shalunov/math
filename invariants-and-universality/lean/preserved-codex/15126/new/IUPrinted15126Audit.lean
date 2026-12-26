import IUPrinted15126Main

open scoped Cardinal
open InvariantsUniversality.ResidualDetector
open IU.Root.Ch17.JointGroups.Boundary
open IUGroupPrinted

universe u

/-- In the trivial variety there are no nontrivial SI factors. Test both
clauses of the corollary with this variety and arbitrary model universe. -/
theorem IUGroupPrinted.trivial_variety_minimum (lam κ : Cardinal.{u})
    (hl : ℵ₀ ≤ lam) (hk : lam ≤ κ) :
    IsLeast (GroupHostCosts (Identities Unit) lam κ) 1 := by
  have h := printed_corollary_15_12_6.{u, 0} lam κ hl hk
  have hrf : AllRF.{u} (Identities Unit) :=
    (h.2 Unit).mpr (fun _ _ _ _ _ => Subsingleton.elim _ _)
  have hc : ∀ (G : Type u) [Group G], GroupModels (Identities Unit) G →
      ∀ x y : G, x * y = y * x := by
    intro G _ hm x y
    have h1 (a : G) : a = 1 :=
      hm (.var 0, .one) (fun _ => Subsingleton.elim (α := Unit) _ _) (fun _ => a)
    rw [h1 x, h1 y]
  simpa only [ite_eq_left hc] using h.1 _ hrf

#check @uniform_finite_SI_bound
#check @exists_SI_quotient
#check @allRF_identities_iff_univ
#check @printed_ordinary_host_numbers_15_12_1_of_original_modular_variety
#check @printed_main_15_12_1
#print GroupCoverFamily
#print GroupHostCosts
#print ResidualCoverFamily
#print BooleanCoverFamily
#check @models_iff_power
#check @groupHostCosts_eq_residual
#check @printed_corollary_15_12_6
#check @printed_group_number_15_12_6

#print axioms uniform_finite_SI_bound
#print axioms exists_SI_quotient
#print axioms allRF_identities_iff_univ
#print axioms printed_ordinary_host_numbers_15_12_1_of_original_modular_variety
#print axioms printed_main_15_12_1
#print axioms trivial_variety_minimum
#print axioms IUGroupPrinted.SIList.finite_structures
#print axioms IUGroupPrinted.SIList.finite_tables
#print axioms IUGroupPrinted.SIList.finite_index
#print axioms IUGroupPrinted.SIList.factor_models
#print axioms IUGroupPrinted.SIList.factor_SI
#print axioms IUGroupPrinted.SIList.factor_iso_iff
#print axioms IUGroupPrinted.SIList.si_of_equiv
#print axioms IUGroupPrinted.SIList.represented
#print axioms IUGroupPrinted.roster_models
#print axioms IUGroupPrinted.separates_factor
#print axioms IUGroupPrinted.separates
#print axioms IUGroupPrinted.models_iff_power
#print axioms IUGroupPrinted.roster_abelian_iff
#print axioms IUGroupPrinted.pointwise_eq
#print axioms IUGroupPrinted.injective_hom_iff
#print axioms IUGroupPrinted.wordTerm_eval
#print axioms IUGroupPrinted.models_iff
#print axioms IUGroupPrinted.recognize
#print axioms IUGroupPrinted.malcev_left
#print axioms IUGroupPrinted.malcev_right
#print axioms IUGroupPrinted.commute_congruences
#print axioms IUGroupPrinted.group_join_rel
#print axioms IUGroupPrinted.group_congruence_modular
#print axioms IUGroupPrinted.groupEquations_modular
#print axioms IUGroupPrinted.term_separation
#print axioms IUGroupPrinted.totalCommutator_diagonal_iff
#print axioms IUGroupPrinted.embeds_iff
#print axioms IUGroupPrinted.residual_iff_models
#print axioms IUGroupPrinted.residual_models_equations
#print axioms IUGroupPrinted.residual_iff_group
#print axioms IUGroupPrinted.groupHostCosts_eq_residual
#print axioms IUGroupPrinted.roster_commutator_iff
#print axioms IUGroupPrinted.printed_group_minimum_15_12_6
#print axioms IUGroupPrinted.printed_corollary_15_12_6
#print axioms IUGroupPrinted.printed_group_number_15_12_6
