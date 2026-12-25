import IUPrinted15121ActualBooleanPowerValueLevelsAndFinitePartitions
import IUPrinted15121ActualAtomlessPowerElementaryEmbeddingsAndFiniteFormulaRepresentatives
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Tactic.Choose

open Set FirstOrder Cardinal

namespace InvariantsUniversality.ResidualDetector

universe u v
noncomputable section

variable {σ : Signature.{v}} {A B D G : Type u}
  [AlgebraOf σ A] [AlgebraOf σ G] [BooleanAlgebra B] [BooleanAlgebra D]

namespace BooleanPower

theorem actualLevel_of_boolean_pullback (j : BoundedLatticeHom D B)
    (f : BooleanPower D A) (a : A) :
    actualLevel ((booleanPowerHomOfBooleanHom (σ := σ) (A := A) j).toFun f) a =
      j (actualLevel f a) := by
  apply StonePoint.mem_ext_of_all_actual_points
  intro p
  rw [actualLevel_read]
  change f (pullbackStonePoint j p) = a ↔ (pullbackStonePoint j p).mem (actualLevel f a)
  exact (actualLevel_read f a _).symm

/-- All actual clopen value levels in the image suffice to factor a
locally constant map through the native Stone pullback. -/
theorem actualPower_factors_of_levels_in_range [Fintype A]
    (j : BoundedLatticeHom D B) (hj : Function.Injective j)
    (f : BooleanPower B A) (h : ∀ a, actualLevel f a ∈ Set.range j) :
    ∃ g : BooleanPower D A, (booleanPowerHomOfBooleanHom (σ := σ) (A := A) j).toFun g = f := by
  classical
  choose z hz using h
  have hp : ActualFiniteLevels z := by
    refine ⟨fun a b hab => hj ?_,hj ?_⟩
    · rw [map_inf,hz,hz,map_bot]
      exact (actualLevel_finite_partition f).1 a b hab
    · rw [map_finset_sup,map_top]
      change Finset.univ.sup (fun a => j (z a)) = ⊤
      have he : (fun a => j (z a)) = actualLevel f := funext hz
      rw [he]
      exact (actualLevel_finite_partition f).2
  refine ⟨actualPowerOfFiniteLevels z hp,actualLevel_ext (fun a => ?_)⟩
  rw [actualLevel_of_boolean_pullback,actualPowerOfFiniteLevels_level,hz]

end BooleanPower

/-- The prescribed subalgebra contains exactly the required collection
of original level sets, with repetitions allowed and no extraneous bound. -/
def actualPowerLevelRoster (f : G → BooleanPower B A) : Set B :=
  Set.range (fun z : G × A => BooleanPower.actualLevel (f z.1) z.2)

theorem actualPowerLevelRoster_card_le [Finite A] (f : G → BooleanPower B A)
    (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) (hG : #G ≤ κ) : #(actualPowerLevelRoster f) ≤ κ := by
  calc
    #(actualPowerLevelRoster f) ≤ #(G × A) :=
      Cardinal.mk_le_of_surjective Set.rangeFactorization_surjective
    _ = #G * #A := by simp only [Cardinal.mk_prod,Cardinal.lift_id]
    _ ≤ κ * κ := mul_le_mul' hG (Cardinal.mk_le_aleph0.trans hκ)
    _ = κ := (Cardinal.mul_eq_max hκ hκ).trans (max_self κ)

/-- Factor the same elementary embedding of the same original G into
the smaller native atomless power once all its actual levels are present. -/
theorem actual_elementary_power_factors_through_prescribed_atomless_levels [Finite A]
    (j : BoundedLatticeHom D B) (hj : Function.Injective j)
    (hD : ∀ d : D, ¬ IsAtom d) (hB : ∀ b : B, ¬ IsAtom b)
    (e : G ↪ₑ[σ.actualFirstOrderLanguage] BooleanPower B A)
    (hLevels : actualPowerLevelRoster e ⊆ Set.range j) :
    ∃ e' : G ↪ₑ[σ.actualFirstOrderLanguage] BooleanPower D A,
      ∀ x, (booleanPowerHomOfBooleanHom (σ := σ) (A := A) j).toFun (e' x) = e x := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  let je := actual_boolean_power_elementary_of_atomless (σ := σ) (A := A) j hj hD hB
  have hFactor (x : G) : ∃ r : BooleanPower D A, je r = e x :=
    BooleanPower.actualPower_factors_of_levels_in_range (σ := σ) j hj (e x) (fun a =>
      hLevels ⟨(x,a),rfl⟩)
  choose r hr using hFactor
  refine ⟨⟨r,fun _ φ x => ?_⟩,hr⟩
  have hEq : je ∘ (r ∘ x) = e ∘ x := funext (fun i => hr (x i))
  calc
    φ.Realize (r ∘ x) ↔ φ.Realize (je ∘ (r ∘ x)) := (je.map_formula φ (r ∘ x)).symm
    _ ↔ φ.Realize x := by rw [hEq]; exact e.map_formula φ x

end
end InvariantsUniversality.ResidualDetector

#print axioms InvariantsUniversality.ResidualDetector.actual_elementary_power_factors_through_prescribed_atomless_levels
