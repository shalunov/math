import IUPrinted15121ActualUltrapowerBooleanPowerFiniteLevelBijection
import IUPrinted15121ActualFinitaryAlgebraFirstOrderLanguageAndStoneTermRead
import Mathlib.ModelTheory.Ultraproducts
import Mathlib.Tactic.Choose

open Filter FirstOrder

namespace InvariantsUniversality.ResidualDetector.BooleanPower

universe u v
noncomputable section

variable {I B A : Type u} [BooleanAlgebra B] [Fintype A] [Nonempty A]
variable {σ : Signature.{v}} [AlgebraOf σ A] (U : Ultrafilter I)

local notation "𝔇" => Germ (U : Filter I) B
local notation "P" => Filter.Product (U : Filter I) (fun _ => BooleanPower B A)
local notation "E" => actualUltrapowerToBooleanPower (B := B) (A := A) U

/-- The actual finite operation table, not just the bijection of the
sets of codes, commutes with passing to the level germs. -/
theorem actualUltrapower_levels_preserves_all_operations (o : σ.Op)
    (f : Fin (σ.arity o) → I → BooleanPower B A) :
    E ((fun k => AlgebraOf.eval o (fun j => f j k) : I → BooleanPower B A) : P) =
      AlgebraOf.eval o (fun j => E (f j : P)) := by
  apply actualLevel_ext
  intro a
  rw [actualUltrapowerToBooleanPower_mk, actualLevel_eval]
  change ((fun k => actualLevel (AlgebraOf.eval o (fun j => f j k)) a : I → B) : 𝔇) = _
  simp only [actualLevel_eval]
  rw [actualGerm_finset_sup]
  apply congrArg (fun x => (actualLevelOperationAddresses o a).sup x)
  funext t
  rw [actualGerm_finset_inf]
  apply congrArg (fun x => Finset.univ.inf x)
  funext j
  exact (actualUltrapowerToBooleanPower_mk U (f j) (t j)).symm

/-- The exact ultrapower identification in the one original
finitary operation language, including its designated constants. -/
def actualUltrapowerBooleanPower_firstOrderEquiv :
    P ≃[σ.actualFirstOrderLanguage] BooleanPower 𝔇 A where
  toEquiv := Equiv.ofBijective E
    ⟨actualUltrapowerToBooleanPower_injective U,actualUltrapowerToBooleanPower_surjective U⟩
  map_fun' := by
    intro n symb a
    obtain ⟨o,ho⟩ := symb
    cases ho
    have hr (i : Fin (σ.arity o)) : ∃ f : I → BooleanPower B A, (f : P) = a i :=
      Quotient.exists_rep (a i)
    choose f hf using hr
    have he : (fun i => (f i : P)) = a := funext hf
    erw [← he, Language.Ultraproduct.funMap_cast]
    exact actualUltrapower_levels_preserves_all_operations U o f
  map_rel' := fun r => Empty.elim r

end
end InvariantsUniversality.ResidualDetector.BooleanPower

#print axioms InvariantsUniversality.ResidualDetector.BooleanPower.actualUltrapowerBooleanPower_firstOrderEquiv
