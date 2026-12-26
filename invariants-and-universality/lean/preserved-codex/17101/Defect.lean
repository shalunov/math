import Linear
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open MeasureTheory TopologicalSpace

namespace IU17101

/-- Averaging the multiplicative difference quotients over normalized Haar measure.
The cocycle identity and left invariance cancel the terms of first order in the error. -/
theorem defect_average (G : MG) [CompactSpace G] (Q : MG) (π : Representation Q) (f : G → Q)
    (hf : @Measurable G Q (borel G) (borel Q) f) (D : ℝ) (hD : 0 < D)
    (hdef : ∀ x y, ‖π.map (f (x*y)) - π.map (f x * f y)‖ ≤ D) :
    ∃ A : G → π.E, @Measurable G π.E (borel G) (borel π.E) A ∧
      (∀ x, ‖A x - π.map (f x)‖ ≤ D) ∧
      (∀ x, A x ∈ closure (convexHull ℝ {p : π.E |
        (∃ z : Q, p = π.map z) ∧ ‖p - π.map (f x)‖ ≤ D})) ∧
      ∀ x y, ‖A (x*y) - A x * A y‖ ≤ 2 * D^2 := by
  let _ : MeasurableSpace G := borel G
  let _ : BorelSpace G := ⟨rfl⟩
  let _ : MeasurableSpace Q := borel Q
  let _ : BorelSpace Q := ⟨rfl⟩
  let _ : MeasurableSpace π.E := borel π.E
  let _ : BorelSpace π.E := ⟨rfl⟩
  let K : PositiveCompacts G := ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  let μ : Measure G := Measure.haarMeasure K
  have hprob : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self (K₀ := K)⟩
  let b (x y : G) := π.map (f (x * y) * (f y)⁻¹)
  have hb : Measurable (Function.uncurry b) :=
    π.cont.measurable.comp
      ((hf.comp (measurable_fst.mul measurable_snd)).mul (hf.comp measurable_snd).inv)
  have hbi (x : G) : Integrable (b x) μ := by
    have h : Measurable (b x) := hb.comp (measurable_const.prodMk measurable_id)
    exact Integrable.of_bound h.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun y => π.norm_le _)
  have hbd (x y : G) : ‖b x y - π.map (f x)‖ ≤ D := by
    have heq : b x y - π.map (f x) =
        (π.map (f (x*y)) - π.map (f x * f y)) * π.map (f y)⁻¹ := by
      rw [sub_mul, ← map_mul, ← map_mul, mul_inv_cancel_right]
    rw [heq]
    exact (norm_mul_le _ _).trans ((mul_le_mul (hdef x y) (π.norm_le _) (norm_nonneg _)
      hD.le).trans_eq (mul_one _))
  have hcocycle (x y z : G) : b x (y*z) * b y z = b (x*y) z := by
    simp only [b, ← map_mul, mul_assoc, inv_mul_cancel_left]
  let A (x : G) := ∫ y, b x y ∂μ
  have havg (u : G → π.E) (C : ℝ) (h : ∀ y, ‖u y‖ ≤ C) :
      ‖∫ y, u y ∂μ‖ ≤ C := by
    simpa using norm_integral_le_of_norm_le_const (μ := μ) (f := u)
      (Filter.Eventually.of_forall h)
  have hA (x : G) : ‖A x - π.map (f x)‖ ≤ D := by
    have h := havg _ D (hbd x)
    rw [integral_sub (hbi x) (integrable_const _)] at h
    simpa [A] using h
  refine ⟨A, hb.stronglyMeasurable.integral_prod_right.measurable, hA, ?_, ?_⟩
  · intro x
    refine (convex_convexHull ℝ _).closure.integral_mem isClosed_closure ?_ (hbi x)
    refine Filter.Eventually.of_forall fun y => subset_closure (subset_convexHull ℝ _ ?_)
    exact ⟨⟨_, rfl⟩, hbd x y⟩
  · intro x y
    let u (z : G) := b x (y*z) - A x
    have hui : Integrable u μ := ((hbi x).comp_mul_left y).sub (integrable_const _)
    have hu0 : (∫ z, u z ∂μ) = 0 := by
      dsimp only [u]
      rw [integral_sub ((hbi x).comp_mul_left y) (integrable_const _),
        integral_mul_left_eq_self (b x) y]
      simp [A]
    have hid : (∫ z, u z * (b y z - π.map (f y)) ∂μ) = A (x*y) - A x * A y := by
      have hz (z : G) : u z * (b y z - π.map (f y)) =
          (b (x*y) z - A x * b y z) - u z * π.map (f y) := by
        rw [mul_sub, ← hcocycle, ← sub_mul]
      simp_rw [hz]
      have hi : Integrable (fun z => b (x*y) z - A x * b y z) μ :=
        (hbi (x*y)).sub ((hbi y).const_mul _)
      rw [integral_sub hi (hui.mul_const _),
        integral_sub (hbi (x*y)) ((hbi y).const_mul _),
        integral_const_mul_of_integrable (hbi y), integral_mul_const_of_integrable hui, hu0,
        zero_mul, sub_zero]
    rw [← hid]
    apply havg
    intro z
    have hub : ‖u z‖ ≤ 2 * D := by
      have h := dist_triangle (b x (y*z)) (π.map (f x)) (A x)
      rw [dist_comm (π.map (f x)) (A x), dist_eq_norm, dist_eq_norm, dist_eq_norm] at h
      rw [two_mul]
      exact h.trans (add_le_add (hbd _ _) (hA x))
    rw [sq, ← mul_assoc]
    exact (norm_mul_le _ _).trans (mul_le_mul hub (hbd y z) (norm_nonneg _)
      (mul_nonneg (by norm_num) hD.le))

end IU17101
