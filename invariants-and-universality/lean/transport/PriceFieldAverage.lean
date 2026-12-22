module

public import PriceFieldMidpoint
public import PriceFieldIntegral
public import PriceFieldLimit
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A Borel field of finite tail midpoint averages with summable L¹ increments. -/

public section
open scoped ENNReal Topology
open Set Filter MeasureTheory

namespace InvariantsUniversality.Transport.FiniteObservable

variable {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]

/-- Exact measurability of a varying countable code evaluation. -/
theorem measurable_midpoint_eval_at_code (U : ℕ → T × X → ℝ)
    (hU : ∀ n, Measurable (U n)) (c : T → MidpointCode) (hc : Measurable c) :
    Measurable (fun z : T × X => MidpointCode.eval U (c z.1) z) := by
  have h : Measurable (fun z : (T × X) × MidpointCode => MidpointCode.eval U z.2 z.1) :=
    measurable_from_prod_countable_left (MidpointCode.measurable_eval U hU)
  exact h.comp (measurable_id.prodMk (hc.comp measurable_fst))

/-- For any measurable bounded sequence on a product with the parameter,
select finite midpoint averages of successive tails measurably. The averages
converge a.e. for every parameter's own finite law. This supplies the
parameter-wise convergence needed for the pointwise price repair. -/
theorem exists_borel_midpoint_averages_ae_limit (μ : T → Measure X)
    (hμf : ∀ t, IsFiniteMeasure (μ t))
    (hμ : ∀ U : Set X, MeasurableSet U → Measurable (fun t => (μ t).real U))
    (U : ℕ → T × X → ℝ) (hU : ∀ n, Measurable (U n)) (W : ℝ)
    (_hW : 0 ≤ W) (hUbd : ∀ n z, 0 ≤ U n z ∧ U n z ≤ W) :
    ∃ c : ℕ → T → MidpointCode, (∀ n, Measurable (c n)) ∧
      (∀ n t, n ≤ (c n t).firstLeaf) ∧
      ∀ t, ∀ᵐ x ∂μ t, ∃ a, Tendsto (fun n => MidpointCode.eval U (c n t) (t,x)) atTop (𝓝 a) := by
  classical
  let Q : MidpointCode → T → ℝ := fun c t => ∫ x, (MidpointCode.eval U c (t,x)) ^ 2 ∂μ t
  have hm (c : MidpointCode) : Measurable (MidpointCode.eval U c) :=
    MidpointCode.measurable_eval U hU c
  have hbd (c : MidpointCode) (z : T × X) : 0 ≤ MidpointCode.eval U c z ∧
      MidpointCode.eval U c z ≤ W := MidpointCode.eval_bounds U W hUbd c z
  have hQ (c : MidpointCode) : Measurable (Q c) :=
    measurable_varying_integral_nonneg μ hμf hμ ((hm c).pow_const 2) (fun _ => sq_nonneg _)
  have hnorm (c : MidpointCode) (z : T × X) : ‖MidpointCode.eval U c z‖ ≤ W := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hbd c z).1]
    exact (hbd c z).2
  have hI (c : MidpointCode) (t : T) : Integrable (fun x => MidpointCode.eval U c (t,x)) (μ t) := by
    have := hμf t
    exact Integrable.of_bound ((hm c).comp measurable_prodMk_left).aestronglyMeasurable W
      (Eventually.of_forall fun x => hnorm c (t,x))
  have hsq (c : MidpointCode) (t : T) : Integrable (fun x => MidpointCode.eval U c (t,x) ^ 2) (μ t) := by
    have := hμf t
    refine Integrable.of_bound (((hm c).comp measurable_prodMk_left).pow_const 2).aestronglyMeasurable
      (W ^ 2) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hbd c (t,x)).1 (hbd c (t,x)).2 2
  have hB (c : MidpointCode) (t : T) : Q c t ≤ (μ t).real univ * W ^ 2 := by
    calc
      _ ≤ ∫ _x : X, W ^ 2 ∂μ t :=
        integral_mono (hsq c t) (by have := hμf t; exact integrable_const _) fun x =>
          pow_le_pow_left₀ (hbd c (t,x)).1 (hbd c (t,x)).2 2
      _ = _ := integral_const _
  let a : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ n
  let δ : ℕ → ℝ := fun n => (a n) ^ 2
  have ha (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have hd (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hdecr (n : ℕ) : δ (n + 1) ≤ δ n := by
    have heq : a (n + 1) = a n * (1/2) := pow_succ _ _
    have hle : a (n + 1) ≤ a n := by rw [heq]; linarith [(ha n).le]
    exact pow_le_pow_left₀ (ha (n + 1)).le hle 2
  obtain ⟨c, L, hcm, _, htail, hnear, hmid⟩ :=
    exists_measurable_midpoint_energy_codes Q hQ
      (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (fun t => (μ t).real univ * W ^ 2) hB δ hd
  refine ⟨c, hcm, htail, ?_⟩
  intro t
  let u : ℕ → X → ℝ := fun n x => MidpointCode.eval U (c n t) (t,x)
  have hum (n : ℕ) : Measurable (u n) := (hm (c n t)).comp measurable_prodMk_left
  have := hμf t
  have hei (n : ℕ) : Integrable (fun x => |u n x - u (n + 1) x|) (μ t) :=
    ((hI (c n t) t).sub (hI (c (n + 1) t) t)).abs
  have hsqi (n : ℕ) : Integrable (fun x => (u n x - u (n + 1) x) ^ 2) (μ t) := by
    refine Integrable.of_bound (((hum n).sub (hum (n + 1))).pow_const 2).aestronglyMeasurable
      (W ^ 2) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    have hx := hbd (c n t) (t,x)
    have hx' := hbd (c (n + 1) t) (t,x)
    apply abs_le.mpr
    change -W ≤ MidpointCode.eval U (c n t) (t,x) - MidpointCode.eval U (c (n + 1) t) (t,x) ∧
      MidpointCode.eval U (c n t) (t,x) - MidpointCode.eval U (c (n + 1) t) (t,x) ≤ W
    constructor <;> linarith
  have hpar (n : ℕ) : (∫ x, (u n x - u (n+1) x)^2 ∂μ t) +
      4 * Q (.mid (c n t) (c (n+1) t)) t = 2 * (Q (c n t) t + Q (c (n+1) t) t) := by
    change (∫ x, (u n x - u (n+1) x)^2 ∂μ t) + 4 * (∫ x, ((u n x + u (n+1) x)/2)^2 ∂μ t) =
      2 * ((∫ x, u n x ^ 2 ∂μ t) + ∫ x, u (n+1) x ^ 2 ∂μ t)
    have hmidI : Integrable (fun x => ((u n x + u (n+1) x)/2)^2) (μ t) :=
      hsq (.mid (c n t) (c (n+1) t)) t
    have h1 : Integrable (fun x => u n x ^ 2) (μ t) := hsq (c n t) t
    have h2 : Integrable (fun x => u (n+1) x ^ 2) (μ t) := hsq (c (n+1) t) t
    rw [← integral_const_mul, ← integral_add (hsqi n) (hmidI.const_mul (4 : ℝ)),
      ← integral_add h1 h2, ← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun _ => by ring
  have hsqbound (n : ℕ) : (∫ x, (u n x - u (n+1) x)^2 ∂μ t) ≤ 12 * δ n := by
    linarith [hpar n, hnear n t, hnear (n + 1) t, hmid n t, hdecr n]
  have hL1 (n : ℕ) : (∫ x, |u n x - u (n + 1) x| ∂μ t) ≤
      ((μ t).real univ + 12) * a n := by
    have hpt (r : ℝ) : |r| ≤ a n + (1 / a n) * r ^ 2 := by
      calc
        |r| ≤ (a n * a n + r ^ 2) / a n := by
          apply (le_div_iff₀ (ha n)).mpr
          nlinarith [sq_nonneg (|r| - a n), sq_abs r,
            mul_nonneg (abs_nonneg r) (ha n).le]
        _ = _ := by field_simp
    calc
      _ ≤ ∫ x, a n + (1 / a n) * (u n x - u (n + 1) x)^2 ∂μ t :=
        integral_mono (hei n) ((integrable_const _).add ((hsqi n).const_mul _))
          (fun x => hpt (u n x - u (n + 1) x))
      _ = (μ t).real univ * a n + (1 / a n) * (∫ x, (u n x - u (n+1) x)^2 ∂μ t) := by
        rw [integral_add (integrable_const _) ((hsqi n).const_mul _), integral_const,
          integral_const_mul, smul_eq_mul]
      _ ≤ (μ t).real univ * a n + (1 / a n) * (12 * δ n) :=
        add_le_add_right (mul_le_mul_of_nonneg_left (hsqbound n) (by positivity : 0 ≤ 1 / a n)) _
      _ = _ := by
        dsimp only [δ]
        field_simp
  have hlin (n : ℕ) : (∫⁻ x, edist (u n x) (u (n + 1) x) ∂μ t) ≤
      ENNReal.ofReal (((μ t).real univ + 12) * a n) := by
    simp_rw [edist_dist, Real.dist_eq]
    rw [← ofReal_integral_eq_lintegral_ofReal (hei n)
      (Eventually.of_forall fun x => abs_nonneg (u n x - u (n+1) x))]
    exact ENNReal.ofReal_le_ofReal (hL1 n)
  have hs : (∑' n, ∫⁻ x, edist (u n x) (u (n+1) x) ∂μ t) ≠ ∞ := by
    have hs' : Summable (fun n => ((μ t).real univ + 12) * a n) :=
      (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left _
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hlin)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs']
    exact ENNReal.ofReal_ne_top
  exact ae_exists_limit_of_summable_lintegral_edist (μ t) u hum hs

end InvariantsUniversality.Transport.FiniteObservable

