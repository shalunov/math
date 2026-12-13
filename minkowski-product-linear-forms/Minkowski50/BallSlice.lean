module

public import Minkowski50.Radial
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

open MeasureTheory Real Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace Inhomogeneous
variable {n : ℕ}

def stitch (x : ℝ) (y : Euc n) : Euc (n+1) :=
  WithLp.toLp 2 (Fin.cons x (WithLp.ofLp y) : Vec (n+1))

@[simp] lemma stitch_zero (x : ℝ) (y : Euc n) : stitch x y 0 = x := by simp [stitch]
@[simp] lemma stitch_succ (x : ℝ) (y : Euc n) (i : Fin n) : stitch x y i.succ = y i := by
  simp [stitch]

lemma stitch_norm (x : ℝ) (y : Euc n) : ‖stitch x y‖^2 = x^2 + ‖y‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ,EuclideanSpace.real_norm_sq_eq]
  simp

lemma stitch_injective : Function.Injective (fun p : ℝ × Euc n => stitch p.1 p.2) := by
  intro p q h
  refine Prod.ext ?_ ?_
  · simpa using congrArg (fun y : Euc (n+1) => y 0) h
  · ext i
    simpa using congrArg (fun y : Euc (n+1) => y i.succ) h

lemma stitch_preserving : MeasurePreserving (fun p : ℝ × Euc n => stitch p.1 p.2)
    (volume.prod volume) volume := by
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
  have h' := (PiLp.volume_preserving_toLp (Fin (n+1))).comp
    (h.comp ((MeasurePreserving.id (volume : Measure ℝ)).prod
      (PiLp.volume_preserving_ofLp (Fin n))))
  convert! h' using 1
  funext p
  simp only [Function.comp_apply,
    MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Equiv.coe_fn_mk,
    Fin.insertNth_zero',stitch]
  rfl

def latit (x : ℝ) : ℝ := √(1-x^2)
lemma latit_nn (x : ℝ) : 0 ≤ latit x := sqrt_nonneg _

lemma stitch_ball (x : ℝ) (y : Euc n) :
    stitch x y ∈ ball 0 1 ↔ y ∈ ball 0 (latit x) := by
  rw [mem_ball,dist_zero_right,mem_ball,dist_zero_right,
    ← sq_lt_sq₀ (norm_nonneg _) zero_le_one,stitch_norm,latit,lt_sqrt (norm_nonneg _)]
  constructor <;> intro h <;> linarith

lemma volume_ballR (hn : 0 < n) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball (0 : Euc n) r) = r^n*ballV n := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [measureReal_def,EuclideanSpace.volume_ball,Fintype.card_fin,ENNReal.toReal_mul,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal hr]
  exact congrArg (r^n * ·) (ENNReal.toReal_ofReal (ballV_pos n).le)

lemma slice_inner (hn : 0 < n) (f : ℝ → ℝ) (x : ℝ) :
    (∫ y : Euc n, (ball (0:Euc (n+1)) 1).indicator (fun z => f (z 0)) (stitch x y)) =
    ballV n * (Ioc (-1:ℝ) 1).indicator (fun t => f t * (latit t)^n) x := by
  have he : (fun y : Euc n => (ball (0:Euc (n+1)) 1).indicator (fun z => f (z 0))
      (stitch x y)) = (ball (0:Euc n) (latit x)).indicator (fun _ => f x) := by
    funext y
    by_cases hy : y ∈ ball 0 (latit x)
    · rw [indicator_of_mem ((stitch_ball x y).mpr hy),indicator_of_mem hy,stitch_zero]
    · rw [indicator_of_notMem (mt (stitch_ball x y).mp hy),indicator_of_notMem hy]
  rw [he,integral_indicator measurableSet_ball,setIntegral_const,volume_ballR hn (latit_nn x),
    smul_eq_mul]
  by_cases hx : x ∈ Ioc (-1:ℝ) 1
  · rw [indicator_of_mem hx]; ring
  · rw [indicator_of_notMem hx]
    have hs : latit x = 0 := by
      simp only [mem_Ioc, not_and_or,not_lt,not_le] at hx
      apply Real.sqrt_eq_zero_of_nonpos
      rcases hx with hx|hx <;> nlinarith
    rw [hs,zero_pow hn.ne',zero_mul,zero_mul,mul_zero]

lemma ball_zero_slice (hn : 0 < n) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ z in ball (0:Euc (n+1)) 1, f (z 0)) =
    ballV n * ∫ t in (-1:ℝ)..1, f t * (latit t)^n := by
  let g : Euc (n+1) → ℝ := (ball 0 1).indicator (fun z => f (z 0))
  have hg : Integrable g volume := by
    refine IntegrableOn.integrable_indicator ?_ measurableSet_ball
    apply IntegrableOn.mono_set _ Metric.ball_subset_closedBall
    exact ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) (by fun_prop)
  rw [← integral_indicator measurableSet_ball]
  have h := stitch_preserving (n:=n)
  rw [← h.integral_comp (h.measurable.measurableEmbedding stitch_injective) g,
    integral_prod (fun p : ℝ × Euc n => g (stitch p.1 p.2)) ((h.integrable_comp hg.1).mpr hg)]
  change (∫ x, ∫ y : Euc n, (ball (0:Euc (n+1)) 1).indicator (fun z => f (z 0)) (stitch x y)) = _
  simp_rw [slice_inner hn f]
  rw [integral_const_mul, integral_indicator measurableSet_Ioc,
    intervalIntegral.integral_of_le (by norm_num)]

lemma ball_slice (hn : 0 < n) {v : Euc (n+1)} (hv : ‖v‖ = 1)
    {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ z in ball (0:Euc (n+1)) 1, f ⟪v,z⟫) =
    ballV n * ∫ t in (-1:ℝ)..1, f t * (latit t)^n := by
  let e : Euc (n+1) := EuclideanSpace.single 0 1
  have he : ‖e‖ = ‖v‖ := by simp [e,hv]
  let U := (ℝ ∙ (e-v))ᗮ.reflection
  have hu : U e = v := Submodule.reflection_sub he
  have hball : U ⁻¹' ball (0:Euc (n+1)) 1 = ball 0 1 := by
    ext z
    simp
  rw [← U.measurePreserving.setIntegral_preimage_emb
    (U.continuous.measurable.measurableEmbedding U.injective) _ _, hball,← ball_zero_slice hn hf]
  refine setIntegral_congr_fun measurableSet_ball fun z _ => ?_
  rw [← hu,U.inner_map_map]
  simp [e,EuclideanSpace.inner_single_left]

end Inhomogeneous
end
