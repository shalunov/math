import IUPrinted15121ActualBooleanPowerValueLevelsAndFinitePartitions
import IUPrinted15121ActualAtomlessBooleanUltrapowerGerm
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Choose

open Filter

namespace InvariantsUniversality.ResidualDetector

universe u
noncomputable section

namespace BooleanPower

variable {I B A : Type u} [BooleanAlgebra B] [Fintype A]

theorem actualGerm_finset_sup {T : Type*} (F : Filter I) (s : Finset T) (x : T → I → B) :
    ((fun i => s.sup (fun t => x t i) : I → B) : Germ F B) =
      s.sup (fun t => (x t : Germ F B)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sup_empty] <;> rfl
  | @insert t s ht ih =>
    simp only [Finset.sup_insert,actualGerm_mk_sup,ih]

theorem actualGerm_finset_inf {T : Type*} (F : Filter I) (s : Finset T) (x : T → I → B) :
    ((fun i => s.inf (fun t => x t i) : I → B) : Germ F B) =
      s.inf (fun t => (x t : Germ F B)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.inf_empty] <;> rfl
  | @insert t s ht ih =>
    simp only [Finset.inf_insert,actualGerm_mk_inf,ih]

variable (U : Ultrafilter I)
local notation "𝔇" => Germ (U : Filter I) B

def actualUltrapowerLevels (f : I → BooleanPower B A) (a : A) : 𝔇 :=
  ((fun i => actualLevel (f i) a : I → B) : 𝔇)

theorem actualUltrapowerLevels_partition (f : I → BooleanPower B A) :
    ActualFiniteLevels (actualUltrapowerLevels U f) := by
  refine ⟨fun a b hab => ?_,?_⟩
  · rw [actualUltrapowerLevels,actualUltrapowerLevels,← actualGerm_mk_inf]
    exact Germ.coe_eq.2 (Filter.Eventually.of_forall
      (fun i => (actualLevel_finite_partition (f i)).1 a b hab))
  · change Finset.univ.sup (fun a => ((fun i => actualLevel (f i) a : I → B) : 𝔇)) = ⊤
    rw [← actualGerm_finset_sup]
    exact Germ.coe_eq.2 (Filter.Eventually.of_forall
      (fun i => (actualLevel_finite_partition (f i)).2))

local notation "P" => Filter.Product (U : Filter I) (fun _ => BooleanPower B A)

/-- Quotient by equality on a U-large set, then take the actual
finite tuple of value-level germs. -/
def actualUltrapowerToBooleanPower : P → BooleanPower 𝔇 A :=
  Quotient.lift
    (fun f => actualPowerOfFiniteLevels (actualUltrapowerLevels U f) (actualUltrapowerLevels_partition U f))
    (fun f g h => actualLevel_ext (fun a => by
      rw [actualPowerOfFiniteLevels_level,actualPowerOfFiniteLevels_level]
      exact Germ.coe_eq.2 (Filter.Eventually.mono h (fun i he => congrArg (fun q => actualLevel q a) he))))

theorem actualUltrapowerToBooleanPower_mk (f : I → BooleanPower B A) (a : A) :
    actualLevel (actualUltrapowerToBooleanPower U (f : P)) a = actualUltrapowerLevels U f a :=
  actualPowerOfFiniteLevels_level _ (actualUltrapowerLevels_partition U f) a

theorem actualUltrapowerToBooleanPower_injective :
    Function.Injective (actualUltrapowerToBooleanPower (B := B) (A := A) U) := by
  intro x y
  refine Quotient.inductionOn₂' x y (fun f g h => ?_)
  have hf (a : A) : actualUltrapowerLevels U f a = actualUltrapowerLevels U g a :=
    (actualUltrapowerToBooleanPower_mk U f a).symm.trans
      ((congrArg (fun q => actualLevel q a) h).trans (actualUltrapowerToBooleanPower_mk U g a))
  have hSame : ∀ᶠ i in U, ∀ a, actualLevel (f i) a = actualLevel (g i) a :=
    Filter.eventually_all.2 (fun a => Germ.coe_eq.1 (hf a))
  exact Quotient.sound' (hSame.mono (fun _ hi => actualLevel_ext hi))

theorem actualUltrapowerToBooleanPower_surjective [Nonempty A] :
    Function.Surjective (actualUltrapowerToBooleanPower (B := B) (A := A) U) := by
  classical
  intro f
  have hRep (a : A) : ∃ x : I → B, (x : 𝔇) = actualLevel f a :=
    Quotient.exists_rep (show 𝔇 from actualLevel f a)
  choose x hx using hRep
  have hDisjoint (a b : A) : ∀ᶠ i in U, a ≠ b → x a i ⊓ x b i = ⊥ := by
    by_cases hab : a = b
    · exact Filter.Eventually.of_forall (fun _ hn => (hn hab).elim)
    · have h : ((fun i => x a i ⊓ x b i : I → B) : 𝔇) = ⊥ := by
        rw [actualGerm_mk_inf,hx,hx]
        exact (actualLevel_finite_partition f).1 a b hab
      exact (Germ.coe_eq.1 h).mono (fun _ h' _ => h')
  have hCover : ∀ᶠ i in U, Finset.univ.sup (fun a => x a i) = ⊤ := by
    apply Germ.coe_eq.1
    rw [actualGerm_finset_sup]
    have he : (fun a => (x a : 𝔇)) = actualLevel f := funext hx
    rw [he]
    exact (actualLevel_finite_partition f).2
  have hGood : ∀ᶠ i in U, ActualFiniteLevels (fun a => x a i) :=
    (Filter.eventually_all.2 (fun a => Filter.eventually_all.2 (hDisjoint a))).and hCover
  let a₀ : A := Classical.choice ‹Nonempty A›
  let g (i : I) : BooleanPower B A :=
    if hi : ActualFiniteLevels (fun a => x a i) then actualPowerOfFiniteLevels _ hi
    else LocallyConstant.const (StonePoint B) a₀
  refine ⟨(g : P),actualLevel_ext (fun a => ?_)⟩
  rw [actualUltrapowerToBooleanPower_mk,← hx a]
  apply Germ.coe_eq.2
  refine hGood.mono (fun i hi => ?_)
  change actualLevel (g i) a = x a i
  exact (congrArg (fun h => actualLevel h a) (dite_eq_left hi)).trans
    (actualPowerOfFiniteLevels_level _ hi a)

end BooleanPower
end
end InvariantsUniversality.ResidualDetector

#print axioms InvariantsUniversality.ResidualDetector.BooleanPower.actualUltrapowerToBooleanPower_injective
#print axioms InvariantsUniversality.ResidualDetector.BooleanPower.actualUltrapowerToBooleanPower_surjective
