import IUGroupHostAdapter
import IUGroupCommutator
import IUPrinted15121Main

/-!
# §15.12.6. The joint universality number of an all-residually-finite group variety

The ordinary minimum from §15.12.1 applies to the finite product constructed
from the identities. The Boolean cost is the public cost for nontrivial Boolean
algebras with injective bounded lattice homomorphisms at the same two bounds.
-/

open scoped Cardinal Classical
open IU.Root.Ch17.JointGroups.Boundary
open InvariantsUniversality.ResidualDetector

namespace IUGroupPrinted

universe u v

/-- The decision in the ordinary minimum tests precisely commutativity
throughout the original variety. -/
theorem roster_commutator_iff (E : Set (GroupWord × GroupWord)) (h : AllRF.{u} E) :
    (∀ a b : roster E h,
      (Congruence.totalCommutator (σ := gSig) (A := roster E h)).Rel a b → a = b) ↔
    ∀ (G : Type u) [Group G], GroupModels E G → ∀ x y : G, x * y = y * x :=
  (totalCommutator_diagonal_iff (roster E h)).trans (roster_abelian_iff E h)

/-- Attainment and minimality for arbitrary identities, including the
trivial variety. No generating group is supplied. -/
theorem printed_group_minimum_15_12_6 (E : Set (GroupWord × GroupWord)) (h : AllRF.{u} E)
    (lam κ : Cardinal.{u}) (hl : ℵ₀ ≤ lam) (hk : lam ≤ κ) :
    IsLeast (GroupHostCosts E lam κ)
      (if ∀ (G : Type u) [Group G], GroupModels E G → ∀ x y : G, x * y = y * x
       then 1 else sInf (BooleanHostCosts lam κ)) := by
  have hm := models_iff.mpr (roster_models E h)
  have hmin := (printed_ordinary_host_numbers_15_12_1_of_original_modular_variety
    (groupEquations E) hm (groupEquations_modular E (roster E h)) lam κ hl hk).1
  rw [groupHostCosts_eq_residual E h]
  simpa only [printedOrdinaryHostNumber15121, roster_commutator_iff E h] using hmin

/-- Both clauses of the printed corollary. The finite-generator criterion
is unconditional and its universe is independent of the model universe. -/
theorem printed_corollary_15_12_6 (lam κ : Cardinal.{u}) (hl : ℵ₀ ≤ lam) (hk : lam ≤ κ) :
    (∀ E : Set (GroupWord × GroupWord), AllRF.{u} E →
      IsLeast (GroupHostCosts E lam κ)
        (if ∀ (G : Type u) [Group G], GroupModels E G → ∀ x y : G, x * y = y * x
         then 1 else sInf (BooleanHostCosts lam κ))) ∧
    (∀ (F : Type v) [Group F] [Finite F], AllRF.{u} (Identities F) ↔
      ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p F) (x y : P), x * y = y * x) :=
  ⟨fun E h => printed_group_minimum_15_12_6 E h lam κ hl hk,
    fun F _ _ => allRF_identities_iff_univ F⟩

/-- The value of the joint universality number, as an infimum. -/
theorem printed_group_number_15_12_6 (E : Set (GroupWord × GroupWord)) (h : AllRF.{u} E)
    (lam κ : Cardinal.{u}) (hl : ℵ₀ ≤ lam) (hk : lam ≤ κ) :
    sInf (GroupHostCosts E lam κ) =
      if ∀ (G : Type u) [Group G], GroupModels E G → ∀ x y : G, x * y = y * x
      then 1 else sInf (BooleanHostCosts lam κ) :=
  (printed_group_minimum_15_12_6 E h lam κ hl hk).csInf_eq

#print axioms printed_corollary_15_12_6
#print axioms printed_group_number_15_12_6

end IUGroupPrinted
