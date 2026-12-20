module
public import SKLeftWickGrowth
public import SKRingContact
public import Mathlib.Probability.Moments.SubGaussian

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped RealInnerProductSpace NNReal
namespace SK

variable {P : Type} [MeasurableSpace P] {μ : Measure P} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem expo_mean_eq_tilted_integral (V f : P → ℝ) :
    (∫ p, f p ∂μ.tilted V) = expoE μ V f := by
  rw [integral_tilted,expoE,expoZ,← integral_div]
  apply integral_congr_ae
  filter_upwards with p
  rw [smul_eq_mul]
  ring

/-- A one-site Hoeffding ceiling, uniform over the entire mark space.
On the exact normalized loop dyad its constant is one half. -/
theorem expo_log_growth_bounded {V f : P → ℝ}
    (hV : Tame V) (hf : Tame f) {R : ℝ} (hR : 0 ≤ R)
    (bnd : ∀ p, |f p| ≤ R) :
    Real.log (expoZ μ (V+f)) ≤ Real.log (expoZ μ V) + expoE μ V f + (1/2:ℝ)*R^2 := by
  let ν := μ.tilted V
  let m := expoE μ V f
  have := isProbabilityMeasure_tilted (tame_int (μ:=μ) (tame_exp hV))
  have hfν : AEMeasurable f ν := hf.1.aemeasurable
  have hr : ∀ᵐ p ∂ν, f p ∈ Icc (-R) R :=
    Eventually.of_forall fun p => abs_le.mp (bnd p)
  have z := hasSubgaussianMGF_of_mem_Icc hfν hr
  have a := z.mgf_le (1:ℝ)
  have em : (∫ p, f p ∂ν) = m := expo_mean_eq_tilted_integral V f
  have p : (((‖R-(-R)‖₊/2)^2:ℝ≥0):ℝ) = R^2 := by
    push_cast
    have e : R-(-R)=2*R := by ring
    rw [Real.norm_eq_abs,e,abs_of_nonneg (by positivity)]
    ring
  rw [em,p] at a
  simp only [mgf,one_mul,one_pow,mul_one] at a
  have ef : (∫ x, Real.exp (f x-m) ∂ν) =
      (expoZ μ (V+f)/expoZ μ V)*Real.exp (-m) := by
    unfold ν
    rw [integral_exp_tilted]
    have e (x : P) : Real.exp ((V+(fun x => f x-m)) x) =
        Real.exp ((V+f) x)*Real.exp (-m) := by
      rw [← Real.exp_add]
      congr 1
      simp only [Pi.add_apply]
      ring
    simp_rw [e,integral_mul_const]
    unfold expoZ
    ring
  rw [ef] at a
  have v := expo_pos (μ:=μ) hV
  have w : 0 < expoZ μ (V+f) := expo_pos (μ:=μ) (tame_add hV hf)
  have q : Real.exp (Real.log (expoZ μ (V+f))-Real.log (expoZ μ V)-m) ≤
      Real.exp (R^2/2) := by
    simpa only [Real.exp_sub,Real.exp_log w,Real.exp_log v,Real.exp_neg,div_eq_mul_inv] using a
  linarith [(Real.exp_le_exp.mp q)]

theorem exact_ring_hoeffding_ceiling {Γ β : ℝ} (hg : 0 ≤ Γ) (hb : 0 < β) {X D : Kern}
    (h : ringFixed Γ β X D) (Y : Kern) :
    ringFree Γ β Y ≤ ringFree Γ β X + inner ℝ (Y-X) D + (1/2:ℝ)*‖Y-X‖^2 := by
  have := free_prob hg hb 1
  have q := expo_log_growth_bounded (μ:=freeLoops 1 Γ β) (local_tilt_tame β X 1)
    (local_tilt_tame β (Y-X) 1) (norm_nonneg (Y-X))
    (fun p => by
      simpa only [localMark,Nat.cast_one,one_mul] using
        (abs_real_inner_le_norm (Y-X) (Qblock β p)).trans
          (mul_le_of_le_one_right (norm_nonneg _) (cross_unit β p p)))
  have l : localMark (n:=1) β X + localMark β (Y-X) = localMark β Y := by
    funext p
    simp [localMark,inner_sub_left]
  rw [l,h (Y-X)] at q
  exact q

/-- At β²<2, the global bounded-dyad ceiling has strictly positive
growth after the actual quadratic penalty is subtracted. With a true
base scalar touch, this bounds EVERY true nearby unmarked optimizer
field without a recovery hypothesis for the smaller canonical circle. -/
theorem actual_weaker_field_lipschitz_beta_sq_lt_two {Γ β t : ℝ}
    (hg : 0 ≤ Γ) (hb : 0 < β) (hβ : β^2 < 2)
    {D Y : Kern} (d : D ∈ optimizerSet β (physicalF Γ β) 0)
    (l : ringFree Γ β (ringField β 1 D) ≤ physicalF Γ β (ringField β 1 D))
    (ht : 0 < t) (ht1 : t ≤ 1) (y : Y ∈ ampCenters Γ β t) :
    ‖ringField β t Y-ringField β 1 D‖ ≤ (2*β^2*‖D‖/(1-β^2*(1/2:ℝ)))*(1-t) := by
  have e : shiftedMark (β^2/4) 0 D = ringField β 1 D := by simp [shiftedMark,ringField,circleScale]
  have h := ring_at_contact hg hb (K:=0) d (by simpa only [e] using l)
  rw [e] at h
  have b : β^2*(1/2:ℝ) < 1 := by linarith
  exact weaker_amp_field_rate_of_ring_growth hg hb ht ht1 y l (by norm_num) b
    (exact_ring_hoeffding_ceiling hg hb h (ringField β t Y))

theorem actual_left_field_quadratic_beta_sq_lt_two {Γ β : ℝ}
    (hg : 0 ≤ Γ) (hb : 0 < β) (hβ : β^2 < 2)
    {D : Kern} (d : D ∈ optimizerSet β (physicalF Γ β) 0)
    (l : ringFree Γ β (ringField β 1 D) ≤ physicalF Γ β (ringField β 1 D)) :
    ActualLeftFieldQuadratic Γ β D := by
  have e : shiftedMark (β^2/4) 0 D = ringField β 1 D := by simp [shiftedMark,ringField,circleScale]
  have h := ring_at_contact hg hb (K:=0) d (by simpa only [e] using l)
  rw [e] at h
  have b : β^2*(1/2:ℝ) < 1 := by linarith
  apply actual_left_field_quadratic_of_wick_growth hg hb l (by norm_num) b
  apply Eventually.frequently
  have hp : ∀ᶠ t in 𝓝[<] (1:ℝ), 0 < t :=
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)
  filter_upwards [hp] with t ht
  obtain ⟨Y,y,_⟩ := amp_attains_upper hg hb ht
  exact ⟨Y,y,exact_ring_hoeffding_ceiling hg hb h (ringField β t Y)⟩

end SK
end
end
#print axioms SK.expo_mean_eq_tilted_integral
#print axioms SK.expo_log_growth_bounded
#print axioms SK.exact_ring_hoeffding_ceiling
#print axioms SK.actual_weaker_field_lipschitz_beta_sq_lt_two
#print axioms SK.actual_left_field_quadratic_beta_sq_lt_two
