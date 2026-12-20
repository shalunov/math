module

public import SKR102AEOrderedModulus
public import SKR102ActualMixedClosed
public import SKR102LocalRealizationPhysicalLower
public import SKActualRingNonnegative

@[expose] public section


noncomputable section
open MeasureTheory Filter Topology Set Marked
open scoped Classical ENNReal Topology

namespace SK

variable {Γ β t χ : ℝ} {D Y : Kern}

/-- Actual covariance kernel equality follows from the exact same-mark
one-site gradient, not from replacing the original variational optimizer
by the canonical Picard iterate. -/
theorem r102_exact_cov_kernel_of_ringFixed (hg : 0≤Γ) (hb : 0<β) {K D : Kern}
    (h : ringFixed Γ β K D) : r102ExactCovKernel Γ β hg hb K=D := by
  let Z := r102ExactCovKernel Γ β hg hb K
  have e (H : Kern) : inner ℝ H Z=inner ℝ H D := by
    rw [←h H,r102_ring_mark_mean_Fubini hg hb]
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [r102_exact_cov_kernel_ae hg hb K] with u hu
    rw [Real.inner_apply]
    change H u * r102ExactCovKernel Γ β hg hb K u=_
    rw [hu]
  have z : inner ℝ (Z-D) (Z-D)=0 := by rw [inner_sub_right,e,sub_self]
  rw [real_inner_self_eq_norm_sq] at z
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp z))

theorem r102_original_base_map_from_touch (hg : 0≤Γ) (hb : 0<β)
    (d : D∈optimizerSet β (physicalF Γ β) 0)
    (touch : ringFree Γ β (ringField β 1 D)≤physicalF Γ β (ringField β 1 D)) :
    r102CanonicalRingMap Γ β 1 hg hb D=D := by
  have e : shiftedMark (β^2/4) 0 D=ringField β 1 D := by simp [shiftedMark,ringField,circleScale]
  have f := ring_at_contact hg hb (K:=0) d (by simpa only [e] using touch)
  rw [e] at f
  exact r102_exact_cov_kernel_of_ringFixed hg hb f

theorem r102_rescaled_field_identical (β t : ℝ) (Y : Kern) :
    ringField (t*β) 1 Y=ringField β t Y := by
  rw [ringField,ringField]
  congr 1
  unfold circleScale
  ring

/-- Actual left amplitude contact is the zero-mark contact at the
rescaled but physically identical model `(Γ/t,tβ)`. The exact one-site
clock rescaling transports the resulting fixed point at the same Y. -/
theorem r102_original_left_map_from_rescaled_touch (hg : 0≤Γ) (hb : 0<β) (ht : 0<t)
    (y : Y∈ampCenters Γ β t)
    (touch : ringFree (Γ/t) (t*β) (ringField (t*β) 1 Y)≤
      physicalF (Γ/t) (t*β) (ringField (t*β) 1 Y)) :
    r102CanonicalRingMap Γ β t hg hb Y=Y := by
  have hgr := div_nonneg hg ht.le
  have hbr := mul_pos ht hb
  have f := r102_original_base_map_from_touch hgr hbr y touch
  have er := r102_canonical_map_ae hgr hbr 1 Y
  rw [f,r102_rescaled_field_identical] at er
  apply Lp.ext
  filter_upwards [r102_canonical_map_ae hg hb t Y,er,ae_clock] with u a b hu
  exact a.trans ((r102_ring_cov_amp_scale hg hb ht _ hu.1 hu.2).symm.trans b.symm)

/-- Supremum excess estimate for the **unordered** genuine two-ring
comparison, with a row cap on the reference model and a column cap on
the response being bounded. The reference and response need not be
ordered, stationary, or spatially homogeneous. -/
theorem r102_unordered_zero_covariance_step
    (hg : 0<Γ) (hb : 0<β) (J L : Kern)
    (hJ : ∀ᵐ u ∂clock2,0≤J u) (hL : ∀ᵐ u ∂clock2,0≤L u)
    (hsym : ∀ᵐ u ∂clock2,max 0 (J u-L u)=max 0 (J u.swap-L u.swap))
    {w a b : ℝ} (hw : 0≤w) (ha : 0≤a)
    (hW : ∀ᵐ u ∂clock2,max 0 (J u-L u)≤w)
    (hrow : ∀ᵐ x ∂clock,β*(∫ z,r102RingCov Γ β (r102OrdinaryMark β L) (x,z) ∂clock)≤a)
    (hcol : ∀ᵐ z ∂clock,β*(∫ x,r102RingCov Γ β (r102OrdinaryMark β J) (x,z) ∂clock)≤b) :
    ∀ᵐ y ∂clock2,r102RingCov Γ β (r102OrdinaryMark β J) y-
      r102RingCov Γ β (r102OrdinaryMark β L) y≤w*(a*b) := by
  let C := r102RingCov Γ β (r102OrdinaryMark β L)
  let U := r102RingCov Γ β (r102OrdinaryMark β J)
  let W (v : ℝ×ℝ) := max 0 (J v-L v)
  have cm : Measurable C := r102_ring_cov_meas hg.le hb _
  have um : Measurable U := r102_ring_cov_meas hg.le hb _
  have Wint : Integrable W clock2 := r102_pos_mark_integrable J L
  have Rc := r102_ordinary_mark_nonnegative β hL
  have Ru := r102_ordinary_mark_nonnegative β hJ
  have I1 : ∀ᵐ x ∂clock,x∈Icc (0:ℝ) 1 :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hu=>Ioc_subset_Icc_self hu
  have r := (Measure.quasiMeasurePreserving_fst (μ:=clock) (ν:=clock)).ae hrow
  have s := (Measure.quasiMeasurePreserving_snd (μ:=clock) (ν:=clock)).ae hcol
  filter_upwards [ae_clock,r,s] with z hz ar br
  let A (x : ℝ) := C (z.1,x)
  let B (x : ℝ) := U (x,z.2)
  have p := r102_actual_ordinary_mixed_comparison hg hb 0 hJ hL hsym hz.1 hz.2
  rw [r102_ring_zero_bias_connected hg hb _ hz.1 hz.2] at p
  have e : (∫ v,C (z.1,v.1)*W v*r102RingConnected Γ β 0 (r102OrdinaryMark β J)
      (v.2,z.2) ∂clock2)=∫ v,A v.1*W v*B v.2 ∂clock2 := by
    apply integral_congr_ae
    filter_upwards [ae_clock] with v hv
    simp only [A,B,U,r102_ring_zero_bias_connected hg hb _ (y:=(v.2,z.2)) hv.2 hz.2]
  change U z-C z≤β^2*∫ v,C (z.1,v.1)*W v*
    r102RingConnected Γ β 0 (r102OrdinaryMark β J) (v.2,z.2) ∂clock2 at p
  rw [e] at p
  have ma : Measurable (fun v : ℝ×ℝ=>A v.1) :=
    cm.comp (measurable_const.prodMk measurable_fst)
  have mb : Measurable (fun v : ℝ×ℝ=>B v.2) :=
    um.comp (measurable_snd.prodMk measurable_const)
  have ba (v : ℝ×ℝ) : |A v.1|≤1 := r102_ring_cov_abs_le_one hg.le hb _ _
  have bb (v : ℝ×ℝ) : |B v.2|≤1 := r102_ring_cov_abs_le_one hg.le hb _ _
  have i : Integrable (fun v : ℝ×ℝ=>A v.1*W v*B v.2) clock2 := by
    have g := r102_integrable_bounded_mul (r102_integrable_bounded_mul Wint ma ba) mb bb
    exact g.congr (Eventually.of_forall fun v=>by ring)
  have j : Integrable (fun v : ℝ×ℝ=>A v.1*w*B v.2) clock2 := by
    have g := r102_integrable_bounded_mul
      (r102_integrable_bounded_mul (integrable_const w : Integrable (fun _ : ℝ×ℝ=>w) clock2) ma ba) mb bb
    exact g.congr (Eventually.of_forall fun v=>by ring)
  have u : (∫ v,A v.1*W v*B v.2 ∂clock2)≤∫ v,A v.1*w*B v.2 ∂clock2 := by
    apply integral_mono_ae i j
    filter_upwards [ae_clock,hW] with v hv wv
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left wv
      (ActualTerminal.actual_ring_cov_nonnegative hg hb _ Rc hz.1 hv.1))
      (ActualTerminal.actual_ring_cov_nonnegative hg hb _ Ru hv.2 hz.2)
  have l := p.trans (mul_le_mul_of_nonneg_left u (sq_nonneg β))
  refine l.trans ?_
  simp_rw [show ∀ v : ℝ×ℝ,A v.1*w*B v.2=w*(A v.1*B v.2) from fun _=>by ring]
  rw [integral_const_mul,integral_prod_mul A B]
  have b0 : 0≤β*(∫ x,B x ∂clock) := by
    apply mul_nonneg hb.le
    apply integral_nonneg_of_ae
    filter_upwards [I1] with x hx
    exact ActualTerminal.actual_ring_cov_nonnegative hg hb _ Ru hx hz.2
  calc
    β^2*(w*((∫ x,A x ∂clock)*(∫ x,B x ∂clock))) =
      w*((β*(∫ x,A x ∂clock))*(β*(∫ x,B x ∂clock))) := by ring
    _ ≤ w*(a*b) := mul_le_mul_of_nonneg_left (mul_le_mul ar br b0 ha) hw

/-- The real left candidate falls below the same strict base, then
approaches it at the exact linear rate in the unit-clock norm.
The only extra smaller-candidate quantitative premise is an actual
column susceptibility cap at amplitude t. -/
theorem r102_original_left_center_rate_of_column_cap (hg : 0<Γ) (hb : 0<β)
    (ht : 0<t) (ht1 : t≤1) (hχ0 : 0≤χ) (hχ : χ<1)
    (hd : ∀ᵐ u ∂clock2,0≤D u) (hy : ∀ᵐ u ∂clock2,0≤Y u)
    (dFix : r102CanonicalRingMap Γ β 1 hg.le hb D=D)
    (yFix : r102CanonicalRingMap Γ β t hg.le hb Y=Y)
    (dRow : ∀ᵐ x ∂clock, β*(∫ z,r102RingCov Γ β (ringField β 1 D) (x,z) ∂clock)≤χ)
    (yCol : ∀ᵐ z ∂clock, (β*t)*(∫ x,r102RingCov Γ β (ringField β t Y) (x,z) ∂clock)≤1) :
    (∀ᵐ u ∂clock2,Y u≤D u) ∧
      ‖Y-D‖≤(2*χ^2/(1-χ^2))*(1-t) := by
  let S : Kern := t^2 • Y
  let U := r102RingCov Γ β (ringField β 1 D)
  let V := r102RingCov Γ β (ringField β t Y)
  have dU : D=ᵐ[clock2] U := by simpa only [dFix] using r102_canonical_map_ae hg.le hb 1 D
  have yV : Y=ᵐ[clock2] V := by simpa only [yFix] using r102_canonical_map_ae hg.le hb t Y
  have yS : ∀ᵐ u ∂clock2,S u=t^2*Y u := Lp.coeFn_smul (t^2) Y
  have sV : S=ᵐ[clock2] fun u=>t^2*V u := by
    filter_upwards [yS,yV] with u a b
    rw [a,b]
  have s0 : ∀ᵐ u ∂clock2,0≤S u := by
    filter_upwards [yS,hy] with u a b
    rw [a]
    exact mul_nonneg (sq_nonneg _) b
  have symm := r102_positive_contrast_symmetric sV dU
    (fun u=>congrArg (t^2 * ·) (r102_ring_cov_symmetric Γ β (ringField β t Y) u))
    (r102_ring_cov_symmetric Γ β (ringField β 1 D))
  have t2 : t^2≤1 := by simpa using pow_le_pow_left₀ ht.le ht1 2
  have q0 : 0≤χ*t := mul_nonneg hχ0 ht.le
  have q1 : χ*t<1 := (mul_le_of_le_one_right hχ0 ht1).trans_lt hχ
  have d1 : ∀ᵐ u ∂clock2,D u≤1 := by
    filter_upwards [dU] with u a
    rw [a]
    exact (le_abs_self _).trans (r102_ring_cov_abs_le_one hg.le hb _ _)
  have y1 : ∀ᵐ u ∂clock2,Y u≤1 := by
    filter_upwards [yV] with u a
    rw [a]
    exact (le_abs_self _).trans (r102_ring_cov_abs_le_one hg.le hb _ _)
  have yc : ∀ᵐ z ∂clock,β*(∫ x,V (x,z) ∂clock)≤1/t := by
    filter_upwards [yCol] with z a
    apply (le_div_iff₀ ht).mpr
    simpa only [V,mul_right_comm β] using a
  have ord : ∀ᵐ u ∂clock2,Y u≤D u := by
    have hbnd : ∀ᵐ u ∂clock2,Y u-D u≤1 := by
      filter_upwards [y1,hd] with u a b
      exact (sub_le_self _ b).trans a
    have : ∀ᵐ u ∂clock2,Y u-D u≤(0:ℝ)/(1-χ*t) := by
      apply r102_ae_affine_contraction q0 q1 (le_refl 0) hbnd
      intro δ hδ hsup
      have hW : ∀ᵐ u ∂clock2,max 0 (S u-D u)≤t^2*δ := by
        filter_upwards [yS,hd,hsup] with u a b c
        rw [a]
        refine max_le (mul_nonneg (sq_nonneg _) hδ) ?_
        nlinarith only [mul_le_mul_of_nonneg_left c (sq_nonneg t),mul_le_of_le_one_left b t2]
      have step := r102_unordered_zero_covariance_step hg hb S D s0 hd symm
        (mul_nonneg (sq_nonneg _) hδ) hχ0 hW
        (by simpa only [r102_mark_field_identification_one] using dRow)
        (by simpa only [S,r102_mark_field_identification] using yc)
      rw [show r102OrdinaryMark β S=ringField β t Y from r102_mark_field_identification β t Y,
        r102_mark_field_identification_one β D] at step
      filter_upwards [step,dU,yV] with u a b c
      rw [b,c,zero_add]
      refine a.trans_eq ?_
      field_simp [ht.ne']
    exact this.mono fun u a=>sub_nonpos.mp (by simpa only [zero_div] using a)
  refine ⟨ord,?_⟩
  have ordMark := r102_canonical_ordered_mark (β:=β) ht.le ht1 (hy.and ord)
  have I : ∀ᵐ z ∂clock,z∈Icc (0:ℝ) 1 :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hz=>Ioc_subset_Icc_self hz
  have vr : ∀ᵐ x ∂clock,β*(∫ z,V (x,z) ∂clock)≤χ := by
    filter_upwards [dRow,I] with x ar hx
    apply le_trans _ ar
    apply mul_le_mul_of_nonneg_left _ hb.le
    have im (K : Kern) : Integrable (fun z=>r102RingCov Γ β K (x,z)) clock :=
      Integrable.of_bound (((r102_ring_cov_meas hg.le hb K).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable) 1
        (Eventually.of_forall fun z=>by rw [Real.norm_eq_abs]; exact r102_ring_cov_abs_le_one hg.le hb K _)
    apply integral_mono_ae (im _) (im _)
    filter_upwards [I] with z hz
    exact r102_ring_cov_monotone hg hb ordMark.1 ordMark.2 hx hz
  have uc : ∀ᵐ z ∂clock, β*(∫ x,U (x,z) ∂clock)≤χ := by
    refine dRow.mono fun z a=>?_
    refine (le_of_eq ?_).trans a
    congr 1
    apply integral_congr_ae
    exact Eventually.of_forall (fun x=>r102_ring_cov_symmetric Γ β (ringField β 1 D) (z,x))
  let a := χ^2*(1-t^2)
  let q := χ^2*t^2
  have a0 : 0≤a := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr t2)
  have p0 : 0≤q := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have sχ : χ^2<1 := by
    simpa using pow_lt_pow_left₀ hχ hχ0 (n:=2) (by decide)
  have pq : q≤χ^2 := mul_le_of_le_one_right (sq_nonneg _) t2
  have p1 : q<1 := pq.trans_lt sχ
  have hbnd : ∀ᵐ u ∂clock2,D u-Y u≤1 := by
    filter_upwards [d1,hy] with u a b
    exact (sub_le_self _ b).trans a
  have bnd : ∀ᵐ u ∂clock2,D u-Y u≤a/(1-q) := by
    apply r102_ae_affine_contraction p0 p1 a0 hbnd
    intro δ hδ hsup
    let w := (1-t^2)+t^2*δ
    have w0 : 0≤w := add_nonneg (sub_nonneg.mpr t2) (mul_nonneg (sq_nonneg _) hδ)
    have hW : ∀ᵐ u ∂clock2,max 0 (D u-S u)≤w := by
      filter_upwards [yS,d1,hsup] with u a b c
      rw [a]
      refine max_le w0 ?_
      dsimp [w]
      nlinarith only [mul_le_mul_of_nonneg_left c (sq_nonneg t),
        mul_le_mul_of_nonneg_left b (sub_nonneg.mpr t2)]
    have rs := r102_unordered_zero_covariance_step hg hb D S hd s0
      (r102_positive_contrast_symmetric dU sV (r102_ring_cov_symmetric Γ β (ringField β 1 D))
        (fun u=>congrArg (t^2 * ·) (r102_ring_cov_symmetric Γ β (ringField β t Y) u)))
      w0 hχ0 hW (by simpa only [S,r102_mark_field_identification] using vr)
      (by simpa only [r102_mark_field_identification_one] using uc)
    rw [show r102OrdinaryMark β S=ringField β t Y from r102_mark_field_identification β t Y,
      r102_mark_field_identification_one β D] at rs
    filter_upwards [rs,dU,yV] with u e f g
    rw [f,g]
    refine e.trans_eq ?_
    dsimp only [a,q,w]
    ring
  have B0 : 0≤a/(1-q) := div_nonneg a0 (sub_pos.mpr p1).le
  have he : ∀ᵐ u ∂clock2,‖(D-Y) u‖≤a/(1-q) := by
    filter_upwards [Lp.coeFn_sub D Y,bnd,ord] with u e f g
    change (D-Y) u=D u-Y u at e
    rw [e,Real.norm_of_nonneg (sub_nonneg.mpr g)]
    exact f
  have N := Lp.norm_le_of_ae_bound B0 he
  rw [norm_sub_rev] at N
  have hM : measureUnivNNReal clock2=1 := by simp [measureUnivNNReal]
  have nq : ‖Y-D‖≤a/(1-q) := by
    simpa only [hM,NNReal.coe_one,Real.one_rpow,one_mul] using N
  have num : a≤(2*χ^2)*(1-t) := by
    dsimp [a]
    nlinarith [mul_nonneg (sq_nonneg χ) (sq_nonneg (1-t))]
  calc
    _ ≤ a/(1-q) := nq
    _ ≤ a/(1-χ^2) := div_le_div_of_nonneg_left a0 (sub_pos.mpr sχ) (sub_le_sub_left pq 1)
    _ ≤ (2*χ^2)*(1-t)/(1-χ^2) := div_le_div_of_nonneg_right num (sub_pos.mpr sχ).le
    _ = _ := by ring

/-- The still-needed actual smaller-amplitude attachment data. In
particular neither order relative to D nor nearness to D is an input.
The marginal cap is the genuine source scalar zero-top susceptibility,
in the rescaled original clock, for this very same true optimizer. -/
structure OriginalR102LeftRescaledContact (Γ β t : ℝ) (Y : Kern) : Prop where
  optimizer : Y∈ampCenters Γ β t
  contact : ringFree (Γ/t) (t*β) (ringField (t*β) 1 Y)≤
    physicalF (Γ/t) (t*β) (ringField (t*β) 1 Y)
  nonnegative : ∀ᵐ u ∂clock2,0≤Y u
  column_cap : ∀ᵐ z ∂clock,(t*β)*(∫ x,r102RingCov (Γ/t) (t*β) (ringField (t*β) 1 Y) (x,z) ∂clock)≤1

/-- Exact left quadratic at the SAME original strict base D: no
optimizer uniqueness, stationarity of the smaller optimizer, proximity,
or order premise. Only genuine rescaled left attachment/contact plus a
unit-clock version of the actual scalar susceptibility cap are needed. -/
theorem r102_original_actual_left_quadratic_of_frequent_rescaled_contact
    (hg : 0<Γ) (hb : 0<β) (hχ0 : 0≤χ) (hχ : χ<1)
    (d : D∈optimizerSet β (physicalF Γ β) 0)
    (touch : ringFree Γ β (ringField β 1 D)≤physicalF Γ β (ringField β 1 D))
    (hd : ∀ᵐ u ∂clock2,0≤D u)
    (dRow : ∀ᵐ x ∂clock,β*(∫ z,r102RingCov Γ β (ringField β 1 D) (x,z) ∂clock)≤χ)
    (left : ∃ᶠ t in 𝓝[<] (1:ℝ),∃ Y : Kern,OriginalR102LeftRescaledContact Γ β t Y) :
    ActualLeftFieldQuadratic Γ β D := by
  have dFix := r102_original_base_map_from_touch hg.le hb d touch
  have hp : ∀ᶠ t in 𝓝[<] (1:ℝ),0<t :=
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)
  have I : ∀ᵐ x ∂clock,x∈Icc (0:ℝ) 1 :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hz=>Ioc_subset_Icc_self hz
  apply actual_left_field_quadratic_of_lipschitz (M:=2*χ^2/(1-χ^2))
  refine (left.and_eventually (hp.and eventually_mem_nhdsWithin)).mono ?_
  rintro t ⟨⟨Y,q⟩,ht,ht1⟩
  change t<1 at ht1
  have yFix := r102_original_left_map_from_rescaled_touch hg.le hb ht q.optimizer q.contact
  have yCol : ∀ᵐ z ∂clock,(β*t)*(∫ x,r102RingCov Γ β (ringField β t Y) (x,z) ∂clock)≤1 := by
    filter_upwards [I,q.column_cap] with z hz a
    rw [mul_comm β t]
    refine (le_of_eq ?_).trans a
    congr 1
    apply integral_congr_ae
    filter_upwards [I] with x hx
    rw [r102_rescaled_field_identical,r102_ring_cov_amp_scale hg.le hb ht _ hx hz]
  refine ⟨Y,q.optimizer,?_⟩
  rw [abs_of_neg (sub_neg.mpr ht1),neg_sub]
  exact (r102_original_left_center_rate_of_column_cap hg hb ht ht1.le hχ0 hχ
    hd q.nonnegative dFix yFix dRow yCol).2

end SK

#print axioms SK.r102_original_base_map_from_touch
#print axioms SK.r102_original_left_map_from_rescaled_touch
#print axioms SK.r102_unordered_zero_covariance_step
#print axioms SK.r102_original_left_center_rate_of_column_cap
#print axioms SK.r102_original_actual_left_quadratic_of_frequent_rescaled_contact
