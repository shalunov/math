import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The real polynomial, and its two changes of measure. -/
open Set MeasureTheory
open scoped NNReal ENNReal
namespace FirstJump.Scalar
noncomputable section

def ε : ℝ := 1 / 8
def g (b : ℝ) : ℝ := b * (1 - b)
def poly (s t b : ℝ) : ℝ := b + ε * g b * (s + b * t)
def rate (b : ℝ) : ℝ := (ε * g b)⁻¹
def c (l : ℕ) : ℝ := rate (1 / l)
def density (b d : ℝ) : ℝ := (ε^2 * g b * g d * |b-d|)⁻¹

variable {s t b d : ℝ}

theorem slope_pos (hb : b ∈ Ioo (0:ℝ) 1) : 0 < ε * g b :=
  mul_pos (by norm_num [ε]) (mul_pos hb.1 (sub_pos.mpr hb.2))

theorem rate_le_c {l : ℕ} (hl : 3 ≤ l) (hb : b ∈ Icc (1 / (l:ℝ)) (1 - 1 / l)) :
    rate b ≤ c l := by
  have L : (3:ℝ) ≤ l := by exact_mod_cast hl
  have ho : 1 / (l:ℝ) ∈ Ioo (0:ℝ) 1 :=
    ⟨by positivity, (div_lt_one (by positivity : (0:ℝ) < l)).mpr (by linarith)⟩
  unfold c rate
  apply inv_anti₀ (slope_pos ho)
  apply mul_le_mul_of_nonneg_left _ (by norm_num [ε])
  unfold g
  nlinarith [mul_nonneg (sub_nonneg.mpr hb.1) (sub_nonneg.mpr hb.2)]

theorem poly_deriv (s t b : ℝ) :
    HasDerivAt (poly s t) (1 + ε * ((1-2*b)*s + (2*b-3*b^2)*t)) b := by
  have h := hasDerivAt_id' b
  have k := (h.mul (h.const_sub 1)).const_mul ε
  convert h.add (k.mul ((h.mul_const t).const_add s)) using 1
  · rfl
  · dsimp [g]
    ring

theorem deriv_bounds (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (hb : b ∈ Icc (0:ℝ) 1) :
    deriv (poly s t) b ∈ Icc (3/4:ℝ) (5/4) := by
  have scale {x a : ℝ} (hx : -1 ≤ x ∧ x ≤ 1) (ha : a ∈ Icc (0:ℝ) 1) :
      -1 ≤ x*a ∧ x*a ≤ 1 := by
    constructor <;> nlinarith [ha.1,ha.2,hx.1,hx.2]
  have h := scale (x:=1-2*b) (by constructor <;> linarith [hb.1,hb.2]) hs
  have k := scale (x:=2*b-3*b^2)
    (by constructor <;> nlinarith [hb.1,hb.2,sq_nonneg (b-1/3)]) ht
  rw [(poly_deriv s t b).deriv]
  unfold ε
  constructor <;> linarith [h.1,h.2,k.1,k.2]

theorem poly_cont (s t : ℝ) : Continuous (poly s t) :=
  continuous_iff_continuousAt.mpr fun b => (poly_deriv s t b).continuousAt

theorem poly_strictMonoOn (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    StrictMonoOn (poly s t) (Icc 0 1) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _) (poly_cont s t).continuousOn
    (fun _ h => lt_of_lt_of_le (by norm_num) (deriv_bounds hs ht (interior_subset h)).1)

theorem poly_maps (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    MapsTo (poly s t) (Icc 0 1) (Icc 0 1) := by
  intro b hb
  have h := (poly_strictMonoOn hs ht).monotoneOn
  have L := h (left_mem_Icc.mpr zero_le_one) hb hb.1
  have U := h hb (right_mem_Icc.mpr zero_le_one) hb.2
  exact ⟨by simpa [poly,g] using L, by simpa [poly,g] using U⟩

theorem poly_bijOn (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    BijOn (poly s t) (Icc 0 1) (Icc 0 1) := by
  refine ⟨poly_maps hs ht, (poly_strictMonoOn hs ht).injOn, ?_⟩
  have h := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num) (poly_cont s t).continuousOn
  simpa only [SurjOn,poly,g,zero_mul,mul_zero,sub_self,add_zero] using h

theorem poly_lipschitz (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    LipschitzOnWith (5/4) (poly s t) (Icc 0 1) := by
  apply (convex_Icc _ _).lipschitzOnWith_of_nnnorm_deriv_le
    (fun x _ => (poly_deriv s t x).differentiableAt)
  intro b hb
  have h := deriv_bounds hs ht hb
  rw [← NNReal.coe_le_coe,coe_nnnorm,Real.norm_eq_abs,abs_of_nonneg (by linarith [h.1])]
  norm_num
  exact h.2

theorem poly_image_le (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    {U : Set ℝ} (hu : U ⊆ Icc 0 1) :
    volume (poly s t '' U) ≤ ENNReal.ofReal (5/4) * volume U := by
  have h := ((poly_lipschitz hs ht).mono hu).hausdorffMeasure_image_le
    (show (0:ℝ) ≤ 1 by norm_num)
  simpa [← ENNReal.ofReal_coe_nnreal] using h

theorem row_preimage (hb : b ∈ Ioo (0:ℝ) 1) (t : ℝ) (U : Set ℝ) :
    volume ((fun s => poly s t b) ⁻¹' U) = ENNReal.ofReal (rate b) * volume U := by
  have h := slope_pos hb
  have e : (fun s => poly s t b) = (b + ·) ∘ (ε * g b * ·) ∘ (b*t + ·) := by
    funext s
    simp [poly, add_comm s]
  rw [e,preimage_comp,preimage_comp,measure_preimage_add,
    Real.volume_preimage_mul_left h.ne',measure_preimage_add,abs_of_pos (inv_pos.mpr h)]
  rfl

def rows (b d : ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  let e := LinearEquiv.finTwoArrow ℝ ℝ
  e.toLinearMap ∘ₗ Matrix.toLin' !![ε*g b, ε*g b*b; ε*g d, ε*g d*d] ∘ₗ e.symm.toLinearMap

theorem det_rows (b d : ℝ) :
    (rows b d).det = ε^2 * g b * g d * (d-b) := by
  unfold rows
  dsimp only
  rw [LinearMap.det_conj, LinearMap.det_toLin', Matrix.det_fin_two_of]
  ring

theorem pair_preimage (hb : b ∈ Ioo (0:ℝ) 1) (hd : d ∈ Ioo (0:ℝ) 1)
    (hne : b ≠ d) (U : Set (ℝ × ℝ)) :
    volume ((fun p : ℝ × ℝ => (poly p.1 p.2 b, poly p.1 p.2 d)) ⁻¹' U) =
      ENNReal.ofReal (density b d) * volume U := by
  have h : 0 < ε^2 * g b * g d := by
    convert mul_pos (slope_pos hb) (slope_pos hd) using 1
    ring
  have nd : (rows b d).det ≠ 0 := by
    rw [det_rows]
    exact mul_ne_zero h.ne' (sub_ne_zero.mpr hne.symm)
  have e : (fun p : ℝ × ℝ => (poly p.1 p.2 b, poly p.1 p.2 d)) =
      ((b,d) + ·) ∘ (rows b d) := by
    funext p
    ext <;> simp [poly,rows,LinearEquiv.finTwoArrow,Matrix.toLin'_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  let : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
    inferInstanceAs (Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ)))
  rw [e,preimage_comp,Measure.addHaar_preimage_linearMap volume nd,
    measure_preimage_add,det_rows,abs_inv,abs_mul,abs_of_pos h,abs_sub_comm d b]
  rfl

end
end FirstJump.Scalar
