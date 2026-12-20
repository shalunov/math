module
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import SKRight17
public import SKClonePressureTailConcentration

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral Finset
open scoped ENNReal NNReal Classical BoundedContinuousFunction RealInnerProductSpace

namespace SK

set_option maxHeartbeats 900000

def r102MarkedSampledDiag (j : ℕ) (x : CloneRetained) : Kern := x.1 (j,j)

theorem r102_marked_sampled_diag_cont (j : ℕ) : Continuous (r102MarkedSampledDiag j) :=
  (continuous_apply (j,j)).comp continuous_fst

set_option maxHeartbeats 2400000 in
private theorem source_marked_Qblock_meas (β : ℝ) (n : ℕ) :
    Measurable (Qblock β : History n → Kern) := by
  let τ : History n → Unit → History n := fun p _=>p
  have ht : Measurable τ := Measurable.of_eval (fun _=>(measurable_id : Measurable (id : History n→History n)))
  let f : (Unit→History n) → Kern := fun p=>Rblock β (p ()) (p ())
  have hf : Measurable f := clone_panel_full_meas (n:=n) β () ()
  exact (hf.comp ht : Measurable (f ∘ τ))

/-- The exact normalized finite probability of the actual external-mark
diagonal ball. The Wick-shifted price is only on the right-hand side. -/
theorem r102_original_marked_diagonal_ball_sample_bound
    {Γ β r : ℝ} {n : ℕ} (hg : 0≤Γ) (hb : 0<β) (hn : 0<n)
    (K D : Kern) (g : Sample n) :
    (clonePanelMarked Γ β 0 K g).real ((Qblock β : History n→Kern) ⁻¹' Metric.ball D r) ≤
      Real.exp ((n:ℝ)*(β^2/4*r^2+
        contactValue β (samplePressure Γ β 1 (-(β^2/4)) g) K D-
        samplePressure Γ β 1 0 g K)) := by
  let A := (Qblock β : History n→Kern) ⁻¹' Metric.ball D r
  let Z := volumeZ Γ β 1 0 K g
  have hm : MeasurableSet A := source_marked_Qblock_meas β n Metric.isOpen_ball.measurableSet
  have hz : 0<Z := volume_pos hg hb 1 0 K g
  have hs : ∀ p ∈ A, ∃ _ : Unit, ‖D-Qblock β p‖^2≤r^2 := by
    intro p hp
    have e : ‖Qblock β p-D‖<r := by
      simpa only [A,Set.mem_preimage,Metric.mem_ball,dist_eq_norm] using hp
    rw [← norm_sub_rev]
    exact ⟨(),pow_le_pow_left₀ (norm_nonneg _) e.le 2⟩
  have hcov := continuum_cover hg hb 1 0 (by positivity : 0≤β^2/4) K g
    (fun _ : Unit=>D) hm hs
  rw [Fintype.sum_unique,touched_exp hg hb hn] at hcov
  have hi := (weight_int hg hb 1 0 K g).integrableOn (s:=A)
  have hh := ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun p=> (Real.exp_pos (1*Gaction β g p+(n:ℝ)*markTerm β 0 K p)).le)
  have hn' : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  have hx : Real.exp ((n:ℝ)*samplePressure Γ β 1 0 g K)=Z := by
    rw [samplePressure,mul_div_cancel₀ _ hn',Real.exp_log hz]
  have hnorm :
      (clonePanelMarked Γ β 0 K g).real A =
        Z⁻¹*(∫ p in A,pathWeight β 1 0 K g p ∂freeLoops n Γ β) := by
    have hnonneg : 0≤∫ p in A,pathWeight β 1 0 K g p ∂freeLoops n Γ β :=
      integral_nonneg (fun p=>(Real.exp_pos _).le)
    unfold clonePanelMarked Measure.real
    rw [Measure.smul_apply,withDensity_apply _ hm,← hh,smul_eq_mul,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (inv_nonneg.mpr hz.le),
      ENNReal.toReal_ofReal hnonneg]
  change (clonePanelMarked Γ β 0 K g).real A≤_
  rw [hnorm]
  refine (mul_le_mul_of_nonneg_left hcov (inv_nonneg.mpr hz.le)).trans_eq ?_
  rw [← hx,← Real.exp_neg,← Real.exp_add,← Real.exp_add]
  congr 1
  ring

/-- Analyze the two actual pressures at their distinct marks. No shrinking
tilt or density transfer is used to identify weak support. -/
private theorem source_marked_annealed_ball_bound
    {Γ β r δ : ℝ} {n : ℕ} (hg : 0≤Γ) (hb : 0<β) (hn : 0<n)
    (K D : Kern) (hd : 0<δ) (b : β^2/4*r^2≤δ)
    (hGap : 4*δ<physicalPressure n Γ β K-contactValue β (correctedPressure n Γ β 1) K D) :
    (∫ g : Sample n,
      (clonePanelMarked Γ β 0 K g).real ((Qblock β : History n→Kern) ⁻¹' Metric.ball D r)
        ∂disorder n)≤ Real.exp (-(n:ℝ)*δ)+2*(β^2/(n:ℝ)/δ^2) := by
  let A := (Qblock β : History n→Kern) ⁻¹' Metric.ball D r
  let p (g : Sample n) := (clonePanelMarked Γ β 0 K g).real A
  let X := shiftedMark (β^2/4) K D
  let B₀ := {g : Sample n | δ≤|centeredMark Γ β 0 K g|}
  let B₁ := {g : Sample n | δ≤|centeredMark Γ β (-(β^2/4)) X g|}
  let B := B₀ ∪ B₁
  let c := Real.exp (-(n:ℝ)*δ)
  have hm : MeasurableSet A := source_marked_Qblock_meas β n Metric.isOpen_ball.measurableSet
  have pm : Measurable p := ((Measure.measurable_coe hm).comp
    (clone_site_actual_marked_measure_meas hg hb 0 K)).ennreal_toReal
  have hB₀ : MeasurableSet B₀ := fluct_meas hg hb K δ n
  have hB₁ : MeasurableSet B₁ := by
    exact measurableSet_le measurable_const
      ((((volume_meas hg hb n 1 (-(β^2/4)) X).log.div_const _).sub measurable_const).abs)
  have hB : MeasurableSet B := hB₀.union hB₁
  have one (g : Sample n) : p g≤1 := by
    have := clone_panel_marked_probability hg hb 0 K g
    exact measureReal_le_one
  have pi : Integrable p (disorder n) := (integrable_const (1:ℝ)).mono'
    pm.aestronglyMeasurable (ae_of_all _ fun g=>by
      rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
      exact one g)
  have hgood (g : Sample n) (h : g∉B) : p g≤c := by
    have h₀ := (abs_lt.mp (lt_of_not_ge (show ¬ δ≤|centeredMark Γ β 0 K g| from
      fun e=>h (Or.inl e)))).1
    have h₁ := (abs_lt.mp (lt_of_not_ge (show ¬ δ≤|centeredMark Γ β (-(β^2/4)) X g| from
      fun e=>h (Or.inr e)))).2
    refine (r102_original_marked_diagonal_ball_sample_bound hg hb hn K D g).trans ?_
    apply Real.exp_le_exp.mpr
    have hS : β^2/4*r^2+contactValue β (samplePressure Γ β 1 (-(β^2/4)) g) K D-
        samplePressure Γ β 1 0 g K≤-δ := by
      change 4*δ < quenched n Γ β 1 0 K -
        (quenched n Γ β 1 (-(1^2*β^2/4)) X-β^2/4*‖D‖^2) at hGap
      simp only [one_pow,one_mul] at hGap
      change -δ < samplePressure Γ β 1 0 g K - quenched n Γ β 1 0 K at h₀
      change samplePressure Γ β 1 (-(β^2/4)) g X -
        quenched n Γ β 1 (-(β^2/4)) X < δ at h₁
      change β^2/4*r^2+(samplePressure Γ β 1 (-(β^2/4)) g X-β^2/4*‖D‖^2)-
        samplePressure Γ β 1 0 g K≤-δ
      linarith only [b,hGap,h₀,h₁]
    exact (mul_le_mul_of_nonneg_left hS (Nat.cast_nonneg _)).trans_eq (by ring)
  have hdom (g : Sample n) : p g≤c+B.indicator (fun _=>(1:ℝ)) g := by
    by_cases h : g∈B
    · rw [indicator_of_mem h]
      exact (one g).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
    · rw [indicator_of_notMem h,add_zero]
      exact hgood g h
  have hI := (integrable_const (μ:=disorder n) c).add ((integrable_const (1:ℝ)).indicator hB)
  have e := integral_mono pi hI hdom
  change (∫ g,p g ∂disorder n)≤∫ g,c+B.indicator (fun _=>(1:ℝ)) g ∂disorder n at e
  rw [integral_add (f:=fun _=>c) (g:=B.indicator (fun _=>(1:ℝ))) (integrable_const _)
    ((integrable_const _).indicator hB),integral_const,probReal_univ,one_smul,
    integral_indicator_const _ hB,smul_eq_mul,mul_one] at e
  have e₀ := clone_squared_markov ((volume_ltwo hg hb n 1 0 K).sub (memLp_const _)) hd
    (finite_variance hg hb hn 0 K)
  have e₁ := clone_squared_markov ((volume_ltwo hg hb n 1 (-(β^2/4)) X).sub (memLp_const _)) hd
    (finite_variance hg hb hn (-(β^2/4)) X)
  have eB := (measureReal_union_le B₀ B₁).trans (add_le_add e₀ e₁)
  have eq : c+(β^2/(n:ℝ)/δ^2+β^2/(n:ℝ)/δ^2) = c+2*(β^2/(n:ℝ)/δ^2) := by ring
  have eb : c+(disorder n).real B ≤ c+(β^2/(n:ℝ)/δ^2+β^2/(n:ℝ)/δ^2) :=
    add_le_add le_rfl eB
  exact e.trans (eb.trans_eq eq)

/-- One original retained replica's diagonal marginal at the SAME external
mark. The calculation integrates the actual normalized probability at fixed
disorder, not its numerator over an annealed denominator. -/
private theorem source_marked_retained_ball_real
    {Γ β r : ℝ} {n : ℕ} (hg : 0≤Γ) (hb : 0<β) (K D : Kern) (i : Fin n) (j : ℕ) :
    (cloneRetainedLaw hg hb 0 K i : Measure CloneRetained).real
      (r102MarkedSampledDiag j ⁻¹' Metric.ball D r) =
    ∫ g : Sample n,(clonePanelMarked Γ β 0 K g).real
      ((Qblock β : History n→Kern) ⁻¹' Metric.ball D r) ∂disorder n := by
  let κ := cloneOriginalInfiniteKernel (n:=n) hg hb 0 K
  let A := (Qblock β : History n→Kern) ⁻¹' Metric.ball D r
  let E := r102MarkedSampledDiag j ⁻¹' Metric.ball D r
  have hm : MeasurableSet A := source_marked_Qblock_meas β n Metric.isOpen_ball.measurableSet
  have hE : MeasurableSet E := (r102_marked_sampled_diag_cont j).measurable Metric.isOpen_ball.measurableSet
  have e : (cloneRetainedLaw hg hb 0 K i : Measure CloneRetained) E =
      ∫⁻ g,(clonePanelMarked Γ β 0 K g) A ∂disorder n := by
    change ((κ ∘ₘ disorder n).map (cloneRetainedActual β i)) E=_
    rw [Measure.map_apply (clone_retained_actual_meas β i) hE,
      Measure.bind_apply (clone_retained_actual_meas β i hE) κ.aemeasurable]
    apply lintegral_congr
    intro g
    have hp : ∀ _ : ℕ, IsProbabilityMeasure (clonePanelMarked Γ β 0 K g) :=
      fun _=>clone_panel_marked_probability hg hb 0 K g
    change (cloneOriginalInfinite Γ β 0 K g) ((fun p : ℕ→History n=>p j)⁻¹' A)=_
    rw [← Measure.map_apply (measurable_pi_apply j) hm,cloneOriginalInfinite,
      @Measure.infinitePi_map_eval ℕ (fun _=>History n) _ (fun _=>clonePanelMarked Γ β 0 K g) hp j]
  have hm' : Measurable (fun g : Sample n=>(clonePanelMarked Γ β 0 K g) A) :=
    (Measure.measurable_coe hm).comp (clone_site_actual_marked_measure_meas hg hb 0 K)
  have hfinite : ∀ᵐ g ∂(disorder n),(clonePanelMarked Γ β 0 K g) A<⊤ := ae_of_all _ fun g=>by
    have := clone_panel_marked_probability hg hb 0 K g
    exact measure_lt_top _ _
  unfold Measure.real
  rw [e,integral_toReal hm'.aemeasurable hfinite]

/-- At fixed β and external K, ORIGINAL retained diagonal support is
contained in original OPTIMIZER support, without stationarity or a
thermal representation hypothesis. A positive pressure deficit kills
one fixed open ball before the weak limit. -/
theorem r102_original_retained_marked_support_optimizer
    {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β) (K : Kern)
    (N : ℕ→ℕ) (hN : Tendsto N atTop atTop) (i : ∀ n,Fin (N n))
    {ρ : ProbabilityMeasure CloneRetained}
    (hρ : Tendsto (fun k=>cloneRetainedLaw hg hb 0 K (i k)) atTop (𝓝 ρ))
    {x : CloneRetained} (hx : x∈ρ.toMeasure.support) (j : ℕ) :
    r102MarkedSampledDiag j x∈optimizerSet β (physicalF Γ β) K := by
  let D := r102MarkedSampledDiag j x
  let F := physicalF Γ β
  let gap := envelope β F K-contactValue β F K D
  have F0 := physicalF_exact hg hb
  have leP : contactValue β F K D≤envelope β F K := le_ciSup (contact_bdd hg hb F0 K) D
  by_contra hn
  have hg0 : 0<gap := sub_pos.mpr (lt_of_le_of_ne leP hn)
  let δ := gap/8
  have hd : 0<δ := by dsimp [δ]; positivity
  have h1 : 4*δ<gap := by dsimp [δ]; linarith only [hg0]
  let r := Real.sqrt (δ/(β^2/4))
  have hb1 : 0<β^2/4 := by positivity
  have hr : 0<r := Real.sqrt_pos.mpr (div_pos hd hb1)
  have hrb : β^2/4*r^2=δ := by
    dsimp [r]
    rw [Real.sq_sqrt (div_nonneg hd.le hb1.le),mul_div_cancel₀ _ hb1.ne']
  have hp := ((marked_pressure_limit hg hb F0 K).sub (pass_contact F0 K D)).comp hN
  have ev := hp.eventually (lt_mem_nhds h1)
  let E := r102MarkedSampledDiag j ⁻¹' Metric.ball D r
  have eopen : IsOpen E := Metric.isOpen_ball.preimage (r102_marked_sampled_diag_cont j)
  have ex : x∈E := Metric.mem_ball_self hr
  have ht : Tendsto (fun n : ℕ=> (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have e1 := volume_exp_zero hd 1
  have e2 : Tendsto (fun n : ℕ=>2*(β^2/(n:ℝ)/δ^2)) atTop (𝓝 0) := by
    simpa only [zero_div,mul_zero] using
      (((tendsto_const_nhds (x:=β^2)).div_atTop ht).div_const (δ^2)).const_mul 2
  have e3 := ((e1.add e2).comp hN)
  simp only [one_mul,zero_add] at e3
  have eB : Tendsto (fun k=>(cloneRetainedLaw hg hb 0 K (i k) : Measure CloneRetained).real E)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds e3
      (Eventually.of_forall fun _=>measureReal_nonneg) ?_
    filter_upwards [ev] with k gk
    change 4*δ<physicalPressure (N k) Γ β K-contactValue β (correctedPressure (N k) Γ β 1) K D at gk
    change (cloneRetainedLaw hg hb 0 K (i k) : Measure CloneRetained).real
      (r102MarkedSampledDiag j ⁻¹' Metric.ball D r)≤_
    rw [source_marked_retained_ball_real hg hb K D (i k) j]
    simpa only [Function.comp_apply,neg_mul] using
      (source_marked_annealed_ball_bound hg hb (Fin.pos (i k)) K D hd hrb.le gk)
  have ec : Tendsto (fun k=>(cloneRetainedLaw hg hb 0 K (i k) : Measure CloneRetained) E)
      atTop (𝓝 0) := by
    have ee := ENNReal.continuous_ofReal.continuousAt.tendsto.comp eB
    rw [ENNReal.ofReal_zero] at ee
    exact ee.congr (fun k=>ENNReal.ofReal_toReal (measure_ne_top _ _))
  have eNull : (ρ : Measure CloneRetained) E=0 := nonpos_iff_eq_zero.mp
    ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto hρ eopen).trans_eq ec.liminf_eq)
  exact ((Measure.mem_support_iff_forall x).mp hx _ (eopen.mem_nhds ex)).ne' eNull

/-- Original pricing at the sampled diagonal and exact primal P(K).
The auxiliary selected array remains distinct. Fixed-K off-diagonal
static suppression is the sole additional physical input to pricing. -/
theorem r102_original_retained_marked_sampled_price
    {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β) (K : Kern)
    (N : ℕ→ℕ) (hN : Tendsto N atTop atTop) (i : ∀ n,Fin (N n))
    {ρ : ProbabilityMeasure CloneRetained}
    (hρ : Tendsto (fun k=>cloneRetainedLaw hg hb 0 K (i k)) atTop (𝓝 ρ))
    (static : RayPhysicalStatic Γ β K) :
    ∀ᵐ x ∂ρ.toMeasure, ∀ j : ℕ,
      let D := r102MarkedSampledDiag j x
      let X := shiftedMark (β^2/4) K D
      D∈optimizerSet β (physicalF Γ β) K ∧
      ∃ (α : ProbabilityMeasure ↥Band) (z : ↥Band),
        AdmissibleTop hb D α.toMeasure z ∧
        continuumPrice Γ β X α.toMeasure = physicalF Γ β X ∧
        continuumPrice Γ β X α.toMeasure-β^2/4*‖D‖^2 =
          envelope β (physicalF Γ β) K := by
  filter_upwards [Measure.support_mem_ae (μ:=ρ.toMeasure)] with x hx
  intro j D X
  have opt : D∈optimizerSet β (physicalF Γ β) K :=
    r102_original_retained_marked_support_optimizer hg hb K N hN i hρ hx j
  obtain ⟨_M,_v,π,z,_A,hz,hp⟩ := marked17_contact hg hb
    (show (1/3:ℝ)∈Set.Ioo (1/4 : ℝ) (1/2) from by norm_num) static opt
  let α : ProbabilityMeasure ↥Band := ⟨overlapMarginal π,inferInstance⟩
  refine ⟨opt,α,z,hz,hp,?_⟩
  change continuumPrice Γ β (shiftedMark (β^2/4) K D) (overlapMarginal π) -
    β^2/4*‖D‖^2 = envelope β (physicalF Γ β) K
  rw [hp]
  exact opt

end SK
end

#print axioms SK.r102_original_marked_diagonal_ball_sample_bound
#print axioms SK.r102_original_retained_marked_support_optimizer
#print axioms SK.r102_original_retained_marked_sampled_price
