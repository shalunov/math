import IUPrinted15123ActualIndependentMaximalProfilesOrdinaryCardinalSum
import IUPrinted15121ActualAbelianOrdinaryHostNumberOne
import IUPrinted15121ActualSmallBooleanCoverSkeletonAndAttainedHostMinimum

open scoped Cardinal

namespace InvariantsUniversality.ResidualDetector.MixedProfiles

universe u v
noncomputable section

variable {σ : Signature.{v}} {m : ℕ}
variable (A : Fin m→Type u) [∀ i,AlgebraOf σ (A i)] [∀ i,Finite (A i)]

/-- The literal operation-preserving projection of an actual profile product. -/
def profileCoordinate (S : OrderedProfile (σ:=σ) A) (i : S.val) :
    Hom σ (ProfileProduct (σ:=σ) A S) (A i.val) where
  toFun x := x i
  preserves := fun _ _ => rfl

theorem profileProduct_models_original_equations (S : OrderedProfile (σ:=σ) A)
    {T : Set (Equation σ)} (hA : ∀ i, ModelsEquations T (A i)) :
    ModelsEquations T (ProfileProduct (σ:=σ) A S) := by
  intro q hq x
  funext i
  let p := profileCoordinate A S i
  exact (Term.eval_hom p q.left x).trans
    ((hA i.val q hq (fun j => p.toFun (x j))).trans (Term.eval_hom p q.right x).symm)

/-- Use the actual commutator with no assumption that the designated
operations include a compatible zero. -/
def profileIsAbelian (S : OrderedProfile (σ:=σ) A) : Prop :=
  ∀ a b : ProfileProduct (σ:=σ) A S,
    (Congruence.totalCommutator (σ:=σ) (A:=ProfileProduct (σ:=σ) A S)).Rel a b → a = b

/-- The cost in the book: one for an abelian profile, the Boolean host number
otherwise, even if the Boolean host number happens to be one here. -/
def maximalProfilePrintedCost («λ» κ : Cardinal.{u}) (q : MaximalProfileClasses (σ:=σ) A) :
    Cardinal.{u} := by
  classical
  exact if profileIsAbelian A (profileRepresentative (σ:=σ) A q.val) then 1
    else sInf (BooleanHostCosts «λ» κ)

theorem maximalProfilePrintedCost_isLeast [Finite σ.Op]
    {T : Set (Equation σ)} (hA : ∀ i,ModelsEquations T (A i))
    (hT : EquationsCongruenceModular T (PUnit.{u+1}))
    («λ» κ : Cardinal.{u}) (hlam : Cardinal.aleph0 ≤ «λ») (hlamκ : «λ» ≤ κ)
    (q : MaximalProfileClasses (σ:=σ) A) :
    IsLeast (ResidualHostCosts (σ:=σ) (MaximalProfileBase (σ:=σ) A q) «λ» κ)
      (maximalProfilePrintedCost (σ:=σ) A «λ» κ q) := by
  classical
  let S := profileRepresentative (σ:=σ) A q.val
  let P := ProfileProduct (σ:=σ) A S
  have hP : ModelsEquations T P := profileProduct_models_original_equations A S hA
  have hTP : EquationsCongruenceModular T P := hT
  by_cases h : profileIsAbelian A (profileRepresentative (σ:=σ) A q.val)
  · have hδ : ∀ a b : P,
        (Congruence.totalCommutator (σ:=σ) (A:=P)).Rel a b → a=b := h
    have hOne := (ActualAffineCoefficient.printed_abelian_boolean_and_residual_host_minimum
      hP hTP hδ «λ» κ hlam hlamκ).2
    simpa only [maximalProfilePrintedCost, ite_eq_left h] using hOne
  · have hδ : ∃ a b : P,
        (Congruence.totalCommutator (σ:=σ) (A:=P)).Rel a b ∧ a≠b := by
      by_contra hn
      apply h
      intro a b hab
      by_contra hne
      exact hn ⟨a,b,hab,hne⟩
    have heq := printed_nonabelian_residual_host_costs T hP hTP hδ «λ» κ hlam hlamκ
    rw [maximalProfilePrintedCost, ite_eq_right h]
    change IsLeast (ResidualHostCosts (σ:=σ) P «λ» κ) _
    rw [heq]
    exact booleanHostCosts_minimum_attained «λ» κ hlamκ

/-- The complete ordinary numerical arm at the original independent guest
and host bounds. It does not invoke model companions. -/
theorem printed_mixed_ordinary_host_number_15_12_3 [Finite σ.Op]
    {T : Set (Equation σ)} (hA : ∀ i,ModelsEquations T (A i))
    (hT : EquationsCongruenceModular T (PUnit.{u+1}))
    («λ» κ : Cardinal.{u}) (hlam : Cardinal.aleph0 ≤ «λ») (hlamκ : «λ» ≤ κ) :
    IsLeast (MixedResidualHostCosts (σ:=σ) A «λ» κ)
      (Cardinal.sum (maximalProfilePrintedCost (σ:=σ) A «λ» κ)) :=
  independent_maximal_profile_cost_sum A «λ» κ hlam (maximalProfilePrintedCost (σ:=σ) A «λ» κ)
    (maximalProfilePrintedCost_isLeast A hA hT «λ» κ hlam hlamκ)

end
end InvariantsUniversality.ResidualDetector.MixedProfiles
