module
public import SKNativeThresholdPhase
public import SKColdPeriodizedTailExact
public import Mathlib.MeasureTheory.Measure.Portmanteau

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Marked Passive Transfer SKCold.Winding
open scoped ENNReal
namespace SKCold
namespace ArticleLeft

/-- The same-phase analytic data from Article §left (not a theorem
that an original strong-support phase produces this data).
The diagonal response is `top + bath.val`. The circle update here is
the true zero-bias loop path Gibbs update in ordinary physical time. -/
structure Residual (μ : Measure PathP) [IsProbabilityMeasure μ]
    {Γ β : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β) where
  top : ℝ
  bath : ColdIterBath
  top_nonneg : 0≤top
  bath_nonneg : ∀ t,0≤bath.val t
  ordinary_mass_cap : (∫ t in centeredPeriod β,bath.val t)≤1
  raw_circle_lower : ∀ t∈centeredPeriod β,
    (physicalCircleUpdate prior hΓ hβ bath).val t≤bath.val t+top

/-- The literal zero extension on the centered ordinary-time period. -/
def centeredResidual (β : ℝ) (K : ColdIterBath) : ℝ→ℝ :=
  (centeredPeriod β).indicator K.val

theorem centeredResidual_integrable (β : ℝ) (K : ColdIterBath) :
    Integrable (centeredResidual β K) := by
  apply (integrable_indicator_iff (s:=centeredPeriod β) measurableSet_Ico).mpr
  have hI : IntegrableOn (fun _ : ℝ => (1:ℝ)) (centeredPeriod β) :=
    integrableOn_const measure_Ico_lt_top.ne
  apply hI.mono' K.property.1.aestronglyMeasurable
  exact Eventually.of_forall fun t => by simpa only [Real.norm_eq_abs] using K.property.2 t

private theorem within_centered_of_abs_lt {t β : ℝ} (h : |t|<β/2) :
    t∈centeredPeriod β :=
  ⟨(abs_lt.mp h).1.le,(abs_lt.mp h).2⟩

/-- Article §left min-clip induction. Neither the uncut circle response
nor the sequence of physical residuals needs to converge. The ordinary
free window is chosen after the depth and lag, before taking the cold limit. -/
theorem fixed_depth_lower_of_top_zero
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ : ℝ}
    (prior : RateP Γ μ) (hΓ : 0<Γ)
    (β : ℕ→ℝ) (hβ : ∀ n,0<β n) (hcold : Tendsto β atTop atTop)
    (phase : ∀ n,Residual μ prior hΓ (hβ n))
    (hq : Tendsto (fun n => (phase n).top) atTop (𝓝 0)) :
    ∀ j t ε, 0<ε → ∀ᶠ n in atTop,
      (physicalFreeLineIter μ j).val t-ε < (phase n).bath.val t := by
  intro j
  induction j with
  | zero =>
    intro t ε hε
    refine .of_forall fun n => ?_
    exact (by simpa only [physicalFreeLineIter,iterZeroBath,zero_sub,neg_lt_zero] using hε :
      (physicalFreeLineIter μ 0).val t-ε<0) |>.trans_le ((phase n).bath_nonneg t)
  | succ j ih =>
    intro t ε hε
    let D := physicalFreeLineIter μ j
    let f := fun n => (phase n).bath
    have hd : ∀ s,0≤D.val s := physicalFreeLineIter_nonneg prior hΓ j
    have he : 0<ε/3 := by positivity
    obtain ⟨T,hT,hGap⟩ := freeLineUpdate_has_window (μ:=μ) D t he
    let z := freeResponse μ T D.val (fun y => signP y 0*signP y t)
    let zN := fun n => freeResponse μ T (fun s => min ((f n).val s) (D.val s))
      (fun y => signP y 0*signP y t)
    have hConv : Tendsto zN atTop (𝓝 z) := bounded_free_clip_limit (μ:=μ) T 0 t f D ih
    have hConv' : ∀ᶠ n in atTop,z-ε/3<zN n := hConv (lt_mem_nhds (by linarith only [he]))
    have htop : ∀ᶠ n in atTop, (phase n).top<ε/3 := hq (gt_mem_nhds he)
    have hWin := hcold.eventually (eventually_gt_atTop (2*(T:ℝ)))
    filter_upwards [hConv',htop,hWin] with n hn hqn hWinN
    have hWinN' : (T:ℝ)<β n/2 := by linarith only [hWinN]
    have hLo : (0:ℝ)∈Icc (-(T:ℝ)) (T:ℝ) :=
      ⟨neg_nonpos.mpr (Nat.cast_nonneg T),Nat.cast_nonneg T⟩
    have hHi : t∈Icc (-(T:ℝ)) (T:ℝ) := ⟨(abs_lt.mp hT).1.le,(abs_lt.mp hT).2.le⟩
    have hs (s : ℝ) : 0≤min ((f n).val s) (D.val s) := le_min ((phase n).bath_nonneg s) (hd s)
    have hsB (s : ℝ) : |min ((f n).val s) (D.val s)|≤1 := by
      rw [abs_of_nonneg (hs s)]
      exact (min_le_right _ _).trans (abs_le.mp (D.property.2 s)).2
    have hCmp := physicalCircle_freeWindow_crop μ prior hΓ (hβ n) hWinN' hLo hHi
      ((f n).property.1.min D.property.1) (f n).property.1 zero_le_one zero_le_one
      hsB (f n).property.2 hs (fun s => min_le_left _ _)
    have hInterior := hT.trans hWinN'
    have hRaw := (phase n).raw_circle_lower t (within_centered_of_abs_lt hInterior)
    change freeResponse (physicalLoopPrior μ (β n)) ((β n)/2) (f n).val
      (fun y => signP y 0*signP y (centeredPhysicalLag (β n) t))≤(f n).val t+(phase n).top at hRaw
    rw [centeredPhysicalLag_eq (hβ n) hInterior] at hRaw
    have hAll : zN n≤(f n).val t+(phase n).top := hCmp.trans hRaw
    change (physicalFreeLineIter μ (j+1)).val t-ε/3<z at hGap
    change (physicalFreeLineIter μ (j+1)).val t-ε<(f n).val t
    linarith only [hGap,hn,hqn,hAll]

/-- The Fatou step uses the actual residual zero-extended from the
centered period, with Lebesgue mass at most one (no division by β). -/
theorem line_cap_of_top_zero
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ : ℝ}
    (prior : RateP Γ μ) (hΓ : 0<Γ)
    (β : ℕ→ℝ) (hβ : ∀ n,0<β n) (hcold : Tendsto β atTop atTop)
    (phase : ∀ n,Residual μ prior hΓ (hβ n))
    (hq : Tendsto (fun n => (phase n).top) atTop (𝓝 0)) :
    CappedPhysicalLine μ := by
  have hDepth := fixed_depth_lower_of_top_zero prior hΓ β hβ hcold phase hq
  apply physicalLineLeast_mass_cap_of_depth prior hΓ zero_le_one
  intro j
  let D := physicalFreeLineIter μ j
  let E := fun n => centeredResidual (β n) (phase n).bath
  have hDn := physicalFreeLineIter_nonneg prior hΓ j
  have hEn (n : ℕ) : ∀ t,0≤E n t := fun t =>
    indicator_nonneg (fun s _ => (phase n).bath_nonneg s) t
  let F := fun n t => ENNReal.ofReal (E n t)
  have hF (n : ℕ) : Measurable (F n) :=
    ((phase n).bath.property.1.indicator measurableSet_Ico).ennreal_ofReal
  have hFU (n : ℕ) : (∫⁻ t,F n t)≤ENNReal.ofReal 1 := by
    change (∫⁻ t,ENNReal.ofReal (E n t))≤ENNReal.ofReal 1
    rw [← ofReal_integral_eq_lintegral_ofReal (centeredResidual_integrable (β n) (phase n).bath)
      (Eventually.of_forall (hEn n))]
    apply ENNReal.ofReal_le_ofReal
    change (∫ t,(centeredPeriod (β n)).indicator (phase n).bath.val t)≤1
    rw [integral_indicator (s:=centeredPeriod (β n)) measurableSet_Ico]
    exact (phase n).ordinary_mass_cap
  have hFt (t : ℝ) : ENNReal.ofReal (D.val t)≤liminf (fun n => F n t) atTop := by
    have hT : Tendsto (fun n => min (E n t) (D.val t)) atTop (𝓝 (D.val t)) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      have he := hcold.eventually (eventually_gt_atTop (2*|t|))
      filter_upwards [hDepth j t ε hε,he] with n hn he'
      have ht : t∈centeredPeriod (β n) := within_centered_of_abs_lt (by linarith only [he'])
      have hE : E n t=(phase n).bath.val t := indicator_of_mem ht _
      rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (min_le_right _ _)),hE]
      have ha : D.val t-ε<min ((phase n).bath.val t) (D.val t) :=
        lt_min hn (by linarith only [hε])
      linarith only [ha]
    rw [← (ENNReal.tendsto_ofReal hT).liminf_eq]
    exact Filter.liminf_le_liminf (.of_forall fun n =>
      ENNReal.ofReal_le_ofReal (min_le_left _ _))
  have hDF : (∫⁻ t,ENNReal.ofReal (D.val t))≤ENNReal.ofReal 1 := by
    calc
      _ ≤ ∫⁻ t,liminf (fun n => F n t) atTop := lintegral_mono hFt
      _ ≤ liminf (fun n => ∫⁻ t,F n t) atTop := lintegral_liminf_le hF
      _ ≤ _ := liminf_le_of_frequently_le' (.of_forall hFU)
  have hDI : Integrable D.val := ⟨D.property.1.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (.of_forall hDn)).mpr (hDF.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hDI,(ENNReal.ofReal_le_ofReal_iff zero_le_one).mp ?_⟩
  rw [lineMass,ofReal_integral_eq_lintegral_ofReal hDI (.of_forall hDn)]
  exact hDF

/-- If the same fixed rate admits no capped line, every such cold
sequence has a positive eventual lower bound for the overlap coordinate.
The extraction takes a cofinal sequence, not a new Gibbs phase. -/
theorem eventual_positive_top
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ : ℝ}
    (prior : RateP Γ μ) (hΓ : 0<Γ) (hNoCap : ¬ CappedPhysicalLine μ)
    (β : ℕ→ℝ) (hβ : ∀ n,0<β n) (hcold : Tendsto β atTop atTop)
    (phase : ∀ n,Residual μ prior hΓ (hβ n)) :
    ∃ a : ℝ,0<a ∧ ∀ᶠ n in atTop,a≤(phase n).top := by
  by_contra h
  have he (k : ℕ) : ∃ n : ℕ,k≤n ∧ (phase n).top<1/((k:ℝ)+1) := by
    have hp : (0:ℝ)<1/((k:ℝ)+1) := by positivity
    have hn : ¬ ∀ᶠ n in atTop,1/((k:ℝ)+1)≤(phase n).top :=
      fun hh => h ⟨_,hp,hh⟩
    have hf : ∃ᶠ n in atTop,(phase n).top<1/((k:ℝ)+1) := by
      simpa only [Filter.Frequently,not_lt] using hn
    exact frequently_atTop.mp hf k
  choose N hNk hNq using he
  have hN : Tendsto N atTop atTop :=
    tendsto_atTop.mpr fun k => (eventually_ge_atTop k).mono fun n hn => hn.trans (hNk n)
  have h0 : Tendsto (fun k => (phase (N k)).top) atTop (𝓝 0) :=
    squeeze_zero (fun k => (phase (N k)).top_nonneg) (fun k => (hNq k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  exact hNoCap (line_cap_of_top_zero prior hΓ (β ∘ N) (fun k => hβ (N k)) (hcold.comp hN)
    (fun k => phase (N k)) h0)

/-- Same-phase folded normalization in article eq:sk-marked-folded:
an actual residual positive measure plus `q δ₀`. Both terms use
frequency (not signed frequency, not angular-frequency doubling).
The existence of this split for each original phase is a separate
many-spin input: nothing here identifies a marked trial with it. -/
structure FoldedSplit (q : ℝ) (law : ProbabilityMeasure ℝ) where
  residual : Measure ℝ
  split : (law : Measure ℝ)=residual+ENNReal.ofReal q • Measure.dirac (0:ℝ)

theorem FoldedSplit.zero_mass {q : ℝ} {law : ProbabilityMeasure ℝ}
    (h : FoldedSplit q law) :
    (law : Measure ℝ) ({0}:Set ℝ)=h.residual ({0}:Set ℝ)+ENNReal.ofReal q := by
  rw [h.split,Measure.add_apply,Measure.smul_apply,smul_eq_mul,Measure.dirac_apply_of_mem (mem_singleton (0:ℝ)),mul_one]

/-- Closed-singleton Portmanteau: no assumption of convergence on
the singleton and no claim that the residual has no zero atom. -/
theorem folded_zero_mass_of_eventual_top
    {q : ℕ→ℝ} {law : ℕ→ProbabilityMeasure ℝ} {cold : ProbabilityMeasure ℝ}
    (hWeak : Tendsto law atTop (𝓝 cold))
    (hFold : ∀ n,FoldedSplit (q n) (law n))
    {a : ℝ} (ha : 0<a) (hTop : ∀ᶠ n in atTop,a≤q n) :
    0<(cold : Measure ℝ) ({0}:Set ℝ) := by
  have hM : ∀ᶠ n in atTop,ENNReal.ofReal a≤(law n : Measure ℝ) ({0}:Set ℝ) := by
    filter_upwards [hTop] with n hn
    rw [(hFold n).zero_mass]
    exact (ENNReal.ofReal_le_ofReal hn).trans (le_add_self)
  have h := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hWeak
    (isClosed_singleton : IsClosed ({0}:Set ℝ))
  exact (ENNReal.ofReal_pos.mpr ha).trans_le ((le_limsup_of_frequently_le' hM.frequently).trans h)

/-- Exact standalone qualitative left elastic conclusion, conditional
only on the per-phase realization data displayed here. β varies only
after each of the sampled physical phases is realized at its own fixed β.
This applies to every weak accumulation (relabel its cofinal subsequence).
No uniqueness, elastic coefficient, or uniform-in-Γ lower bound. -/
theorem original_folded_cold_elastic_of_article_phase
    (μ : ℝ→Measure PathP) [∀ r,IsProbabilityMeasure (μ r)] (prior : RateFamily μ)
    {Γ : ℝ} (hΓ₁ : 1<Γ) (hLeft : Γ<PhysicalCapThreshold μ)
    (β : ℕ→ℝ) (hβ : ∀ n,0<β n) (hcold : Tendsto β atTop atTop)
    (phase : ∀ n,Residual (μ Γ) (prior Γ (zero_lt_one.trans hΓ₁))
      (zero_lt_one.trans hΓ₁) (hβ n))
    (law : ℕ→ProbabilityMeasure ℝ) (hFold : ∀ n,FoldedSplit (phase n).top (law n))
    (cold : ProbabilityMeasure ℝ) (hWeak : Tendsto law atTop (𝓝 cold)) :
    0<(cold : Measure ℝ) ({0}:Set ℝ) := by
  let hΓ : 0<Γ := zero_lt_one.trans hΓ₁
  have hNo : ¬ CappedPhysicalLine (μ Γ) := by
    intro hC
    have hBd : BddBelow (PhysicalCapRates μ) := ⟨0,fun _ hr => hr.1.le⟩
    have hMem : Γ∈PhysicalCapRates μ := ⟨hΓ,hC⟩
    exact hLeft.not_ge (csInf_le hBd hMem)
  obtain ⟨a,ha,hTodos⟩ := eventual_positive_top (prior Γ hΓ) hΓ hNo β hβ hcold phase
  exact folded_zero_mass_of_eventual_top hWeak hFold ha hTodos

/-- Every cofinal weak accumulation of the original fixed-temperature
phase sequence satisfies the same left elastic conclusion. The index
of the phase and its folded measure are transported together. -/
theorem original_folded_cold_elastic_of_article_accumulation
    (μ : ℝ→Measure PathP) [∀ r,IsProbabilityMeasure (μ r)] (prior : RateFamily μ)
    {Γ : ℝ} (hΓ₁ : 1<Γ) (hLeft : Γ<PhysicalCapThreshold μ)
    (β : ℕ→ℝ) (hβ : ∀ n,0<β n) (hcold : Tendsto β atTop atTop)
    (phase : ∀ n,Residual (μ Γ) (prior Γ (zero_lt_one.trans hΓ₁))
      (zero_lt_one.trans hΓ₁) (hβ n))
    (law : ℕ→ProbabilityMeasure ℝ) (hFold : ∀ n,FoldedSplit (phase n).top (law n))
    (φ : ℕ→ℕ) (hφ : Tendsto φ atTop atTop)
    (cold : ProbabilityMeasure ℝ) (hWeak : Tendsto (law ∘ φ) atTop (𝓝 cold)) :
    0<(cold : Measure ℝ) ({0}:Set ℝ) :=
  original_folded_cold_elastic_of_article_phase μ prior hΓ₁ hLeft (β ∘ φ) (fun n => hβ (φ n))
    (hcold.comp hφ) (fun n => phase (φ n)) (law ∘ φ) (fun n => hFold (φ n)) cold hWeak

end ArticleLeft
end SKCold
end

#print axioms SKCold.ArticleLeft.fixed_depth_lower_of_top_zero
#print axioms SKCold.ArticleLeft.line_cap_of_top_zero
#print axioms SKCold.ArticleLeft.eventual_positive_top
#print axioms SKCold.ArticleLeft.FoldedSplit.zero_mass
#print axioms SKCold.ArticleLeft.folded_zero_mass_of_eventual_top
#print axioms SKCold.ArticleLeft.original_folded_cold_elastic_of_article_phase
#print axioms SKCold.ArticleLeft.original_folded_cold_elastic_of_article_accumulation
