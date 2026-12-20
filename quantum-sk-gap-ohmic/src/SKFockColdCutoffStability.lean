module

public import SKFockThermalCutoffStability
public import SKFockCanonicalRemoval

@[expose] public section

namespace SKFock

open Filter MeasureTheory Set
open scoped Topology ENNReal

/-- On a diverging physical clock, a known pair of cold limits inherits
exactly the beta-uniform L1 bound on their signed difference, with no
uniform cold small-time or moment assumption. This does not supply the
physical cold-limit identifications. -/
theorem cold_cutoff_L1_of_ring {β : ℕ → ℝ} (hb : ∀ n, 0<β n)
    (hInfinity : Tendsto β atTop atTop)
    {C D : ℕ → ℝ → ℝ} (Cm : ∀ n, Measurable (C n)) (Dm : ∀ n, Measurable (D n))
    (Cp : ∀ n, Function.Periodic (C n) (β n)) (Dp : ∀ n, Function.Periodic (D n) (β n))
    (CC : ∀ n t, |C n t| ≤ 1) (DD : ∀ n t, |D n t| ≤ 1)
    {c d : ℝ → ℝ} (cm : Measurable c) (dm : Measurable d)
    (hc : ∀ᵐ t ∂(volume : Measure ℝ), Tendsto (fun n => C n t) atTop (𝓝 (c t)))
    (hd : ∀ᵐ t ∂(volume : Measure ℝ), Tendsto (fun n => D n t) atTop (𝓝 (d t)))
    {E : ℝ} (hE : 0≤E)
    (hRing : ∀ n, (∫ t in 0..β n, |C n t-D n t|) ≤ E) :
    Integrable (fun t => |c t-d t|) ∧ (∫ t, |c t-d t|) ≤ E := by
  let cut (n : ℕ) : Set ℝ := Ioc (-(β n/2)) (β n/2)
  let f (n : ℕ) (t : ℝ) := |C n t-D n t|
  let g (n : ℕ) := (cut n).indicator (f n)
  let F (n : ℕ) (t : ℝ) := ENNReal.ofReal (g n t)
  have hf (n : ℕ) : Measurable (f n) := ((Cm n).sub (Dm n)).abs
  have hG (n : ℕ) : Measurable (g n) := (hf n).indicator measurableSet_Ioc
  have hF (n : ℕ) : Measurable (F n) := (hG n).ennreal_ofReal
  have hgn (n : ℕ) (t : ℝ) : 0≤g n t := by
    change 0 ≤ (cut n).indicator (f n) t
    by_cases ht : t ∈ cut n
    · rw [indicator_of_mem ht]
      exact abs_nonneg _
    · rw [indicator_of_notMem ht]
  have hig (n : ℕ) : Integrable (g n) := by
    apply (integrable_indicator_iff measurableSet_Ioc).mpr
    apply Integrable.of_bound (hf n).aestronglyMeasurable 2
    filter_upwards with t
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    exact (abs_sub _ _).trans (by linarith [CC n t,DD n t])
  have hμg (n : ℕ) : (∫ t, g n t) ≤ E := by
    change (∫ t, (cut n).indicator (f n) t) ≤ E
    rw [integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le (show -(β n/2)≤β n/2 by linarith [hb n])]
    have hp : Function.Periodic (f n) (β n) := by
      intro t
      unfold f
      rw [Cp n,Dp n]
    have hq : (∫ t in -(β n/2)..β n/2, f n t) = ∫ t in 0..β n, f n t := by
      convert hp.intervalIntegral_add_eq (-(β n/2)) 0 using 2 <;> ring
    exact hq.trans_le (hRing n)
  have hFg (n : ℕ) : (∫⁻ t, F n t) ≤ ENNReal.ofReal E := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hig n) (Eventually.of_forall (hgn n))]
    exact ENNReal.ofReal_le_ofReal (hμg n)
  have hlim : ∀ᵐ t ∂(volume : Measure ℝ),
      Tendsto (fun n => F n t) atTop (𝓝 (ENNReal.ofReal |c t-d t|)) := by
    filter_upwards [hc,hd] with t hct hdt
    have ht : Tendsto (fun n => f n t) atTop (𝓝 |c t-d t|) := (hct.sub hdt).abs
    have hx : ∀ᶠ n in atTop, t ∈ cut n := by
      filter_upwards [hInfinity.eventually (eventually_gt_atTop (2*|t|))] with n hn
      exact ⟨by linarith [neg_abs_le t],by linarith [le_abs_self t]⟩
    refine (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht).congr' ?_
    filter_upwards [hx] with n hn
    change ENNReal.ofReal (f n t)=ENNReal.ofReal (g n t)
    change ENNReal.ofReal (f n t) = ENNReal.ofReal ((cut n).indicator (f n) t)
    rw [indicator_of_mem hn]
  have hFatou : (∫⁻ t, ENNReal.ofReal |c t-d t|) ≤ ENNReal.ofReal E := by
    calc
      _ = ∫⁻ t, liminf (fun n => F n t) atTop := by
        apply lintegral_congr_ae
        exact hlim.mono fun _ ht => ht.liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ t, F n t) atTop := lintegral_liminf_le hF
      _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall hFg)
  have hI : Integrable (fun t => |c t-d t|) := by
    refine ⟨((cm.sub dm).abs).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => abs_nonneg _)]
    exact hFatou.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hI,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _ => abs_nonneg _)] at hFatou
  exact (ENNReal.ofReal_le_ofReal_iff hE).mp hFatou

/-- If normalized true ground-lag cosine formulas and the physical L1 cutoff
limit are known, no separate weak-spectral or static matching is required. -/
theorem original_canonical_removal_of_true_L1_match (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hpos : ∀ᵐ w ∂μ, 0<w) (hχ : Integrable (fun w => 2/w) μ)
    (hχpos : 0<∫ w, 2/w ∂μ) (Γ : ℝ)
    (b : ∀ n, CutoffGround μ Γ n) (c : ℕ → ℝ → ℝ)
    (hInt : ∀ n, Integrable (c n))
    (hCos : ∀ n s, s≠0 → (b n).axis (s^2) = ∫ t, Real.cos (s*t)*c n t)
    (hL1 : Tendsto (fun n => ∫ t, |c n t-Passive.line μ t|) atTop (𝓝 0)) :
    ∃ σ : Measure ℝ, IsFiniteMeasure σ ∧
      Transfer.Removal (fun _ : Unit => Passive.line μ) (Passive.line μ) (fun _ => σ) := by
  apply original_canonical_removal_of_positive_axis_match μ hpos hχ hχpos Γ b
  intro x hx
  let s := Real.sqrt x
  have hs : s^2=x := Real.sq_sqrt hx.le
  let H (n : ℕ) := ∫ t, Real.cos (s*t)*c n t
  let L := ∫ t, Real.cos (s*t)*Passive.line μ t
  have hi := bareLine_integrable μ hpos hχ
  have hcos (f : ℝ → ℝ) (hf : Integrable f) :
      Integrable (fun t => Real.cos (s*t)*f t) :=
    hf.bdd_mul (by fun_prop) (Eventually.of_forall fun t => Real.abs_cos_le_one (s*t))
  have hbound (n : ℕ) : |H n-L| ≤ ∫ t, |c n t-Passive.line μ t| := by
    dsimp only [H,L]
    rw [← integral_sub (hcos _ (hInt n)) (hcos _ hi)]
    apply (abs_integral_le_integral_abs).trans
    have hI := (hcos _ (hInt n)).sub (hcos _ hi)
    apply integral_mono hI.abs ((hInt n).sub hi).abs
    intro t
    change |Real.cos (s*t)*c n t-Real.cos (s*t)*Passive.line μ t| ≤ _
    rw [← mul_sub, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
  have Ht : Tendsto H atTop (𝓝 L) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp_rw [Real.dist_eq]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le (f := fun n => |H n-L|)
      tendsto_const_nhds hL1 (fun _ => abs_nonneg _) hbound
  have hm : L = selfBathAxis μ x := by
    dsimp only [L]
    rw [← hs]
    exact (Transfer.spectral_integral hpos hi).2.2 s
  rw [← hm]
  refine Ht.congr fun n => ?_
  rw [← hs,hCos n s (Real.sqrt_ne_zero'.mpr hx)]

end SKFock

#print axioms SKFock.cold_cutoff_L1_of_ring
#print axioms SKFock.original_canonical_removal_of_true_L1_match
