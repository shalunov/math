module

public import SKR102UnmarkedActualWholeClock

@[expose] public section


noncomputable section
open MeasureTheory Filter Set Topology ProbabilityTheory Marked
open scoped ENNReal RealInnerProductSpace
namespace SK
open SKCold SKPressureContact ScalarCascade

/-- Folded original thermal laws attain their minimum at β/2, with
no external positivity or spectral moment requirement. -/
theorem original_folded_physical_midpoint_floor {β : ℝ} (hb : 0<β)
    {H : ℝ→ℝ} {ν : Measure ℝ} (f : FoldedLaw β H ν) {s : ℝ}
    (hs : s∈Icc (0:ℝ) β) : H (β/2)≤H s := by
  let _ : IsProbabilityMeasure ν := f.prob
  have hmid : β/2∈Icc (0:ℝ) β := ⟨by positivity,by linarith only [hb]⟩
  have hI (t : ℝ) (ht : t∈Icc (0:ℝ) β) : Integrable (thermal β t) ν :=
    (integrable_const (1:ℝ)).mono' (thermal_kernel_cont β t).aestronglyMeasurable
      (f.support.mono (fun _ h=>by
        have q := thermal_unit hb ht h
        simpa only [Real.norm_eq_abs,abs_of_nonneg q.1] using q.2))
  rw [f.value _ hmid,f.value _ hs]
  apply integral_mono_ae (hI _ hmid) (hI _ hs)
  filter_upwards [f.support] with x _
  unfold thermal
  apply div_le_div_of_nonneg_right _ (by positivity)
  have E : Real.exp (-s*x/2)*Real.exp (-(β-s)*x/2)=Real.exp (-(β/2)*x) := by
    rw [←Real.exp_add]
    congr 1
    ring
  have e₁ : Real.exp (-s*x/2)^2=Real.exp (-s*x) := by
    rw [pow_two,←Real.exp_add]
    congr 1
    ring
  have e₂ : Real.exp (-(β-s)*x/2)^2=Real.exp (-(β-s)*x) := by
    rw [pow_two,←Real.exp_add]
    congr 1
    ring
  have e₃ : -(β-β/2)*x= -(β/2)*x := by ring
  rw [e₃]
  nlinarith only [sq_nonneg (Real.exp (-s*x/2)-Real.exp (-(β-s)*x/2)),E,e₁,e₂]

private theorem uMid_dyad_mass {β : ℝ} (hb : 0<β) {f : ℝ→ℝ} (hf : Tame f)
    (hp : Function.Periodic f β) :
    β*(∫ a,r102CircleDyad β f a ∂clock2)=∫ t in (0:ℝ)..β,f t := by
  rw [integral_prod_symm _ (tame_int
    ⟨r102_circle_dyad_meas hf.1,hf.2.choose,fun _=>hf.2.choose_spec _⟩),←integral_const_mul]
  simp_rw [r102_circle_col_mass hb hp]
  simp

private theorem uMid_ringField_eq_ordinary (β : ℝ) (D : Kern) :
    ringField β 1 D = r102OrdinaryMark β D := by
  unfold ringField r102OrdinaryMark circleScale
  congr 1
  ring

private theorem uMid_retained_mark_floor_ae {Γ β : ℝ} {hb : 0<β}
    {D : Kern} {w : GridSpace β} (ret : retainedMark Γ hb D w) {q : ℝ}
    (mid : q≤profile Γ hb w (β/2)) : ∀ᵐ v ∂clock2,q≤D v := by
  obtain ⟨ν,f⟩ := ret.2.1.exists
  filter_upwards [ret.2.2.2.1,ae_clock] with v e hv
  change profile Γ hb w |β*v.1-β*v.2|=D v at e
  rw [←e]
  exact mid.trans (original_folded_physical_midpoint_floor hb f
    (time_gap (clock_duration hb hv.1) (clock_duration hb hv.2)))

private theorem uMid_residual_dyad {β : ℝ} (hb : 0<β) {H : ℝ→ℝ} {D : Kern} {q : ℝ}
    (rep : r102CircleDyad β H =ᵐ[clock2] D) (hLit : ∀ᵐ v ∂clock2,q≤D v) :
    let R := fun t=>max 0 (H t-q)
    r102CircleDyad β R =ᵐ[clock2] r102PhysicalMarkedResidualField hb 0 D q ∧
    r102CircleDyad β R =ᵐ[clock2] r102CircleDyad β (fun t=>H t-q) := by
  let R := fun t=>max 0 (H t-q)
  have eq : r102CircleDyad β R =ᵐ[clock2] r102CircleDyad β (fun t=>H t-q) := by
    filter_upwards [rep,hLit] with v a b
    change max 0 (H (β*(v.1-v.2))-q)=H (β*(v.1-v.2))-q
    exact max_eq_right (sub_nonneg.mpr (b.trans_eq a.symm))
  have c0 : (fun _:ℝ×ℝ=>(1:ℝ)) =ᵐ[clock2] (probeMark hb 0 : Kern) := by
    filter_upwards [(osc_mem hb 0).coeFn_toLp] with v h
    simpa only [probeMark,oscillator,abs_zero,thermal_zero] using h.symm
  refine ⟨eq.trans ?_,eq⟩
  have J : r102PhysicalMarkedResidualField hb 0 D q=D-q • probeMark hb 0 := by
    simp [r102PhysicalMarkedResidualField]
  rw [J]
  filter_upwards [rep,c0,Lp.coeFn_smul q (probeMark hb 0),Lp.coeFn_sub D (q • probeMark hb 0)]
    with v erep e0 sc sub
  change (q • probeMark hb 0 : Kern) v=q*probeMark hb 0 v at sc
  change (D-q • probeMark hb 0 : Kern) v=D v-(q • probeMark hb 0 : Kern) v at sub
  change H (β*(v.1-v.2))=D v at erep
  change H (β*(v.1-v.2))-q=(D-q • probeMark hb 0 : Kern) v
  rw [sub,sc,←e0,mul_one,←erep]

/-- The connected covariance in the exact original retained thermal row
is the signed-current covariance at the same literal residual, field y/β,
and normalized clock pins. No new stationary law is introduced. -/
theorem original_unmarked_thermal_connected_eq_current {Γ β : ℝ} (hg : 0≤Γ)
    (hb : 0<β) (D : Kern) (q y : ℝ) (v : ℝ×ℝ) :
    spinConnected (thermalTilt Γ hb D q y) (β*v.1) (β*v.2) =
      r102RingConnected Γ β (y/β)
        (r102OrdinaryMark β (r102PhysicalMarkedResidualField hb 0 D q)) v := by
  have := free_prob hg hb 1
  rw [thermal_identification hg hb D q y]
  have ee : (fun p : History 1 => spinExp β (shiftedMark (β^2/4) 0 D) q y p) =
      r102RingTilt β (y/β) (r102OrdinaryMark β (r102PhysicalMarkedResidualField hb 0 D q)) :=
    funext (r102_actual_marked_terminal_exponent_match hb 0 D q y)
  have mm : Tame (spinExp β (shiftedMark (β^2/4) 0 D) q y) := spin_bounded ..
  have xx (p : History 1) : spin p 0 (β*v.1)*spin p 0 (β*v.2)=crossQ β p p v := by
    simp [crossQ,overlap,spin]
  unfold spinConnected conditionalSite r102RingConnected
  simp_rw [reweight_int mm]
  simp only [ee,xx,r102RingSpin,expoE]

/-- Existing genuine Pass13 attached thermal row, transported to the actual
signed-current observer. In particular, construction of a true forward law
for one selected α supplies exactly this equality without any extra
stationarity, common-clock, or exogenous matched-witness assumption. -/
theorem original_unmarked_terminal_average_of_retained {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β)
    {D : Kern} {w : GridSpace β} (ret : retainedMark Γ hb D w)
    {α : Measure ↥Band} [IsProbabilityMeasure α] {z : ↥Band}
    (a : AdmissibleTop hb D α z)
    (price : continuumPrice Γ β (shiftedMark (β^2/4) 0 D) α =
      physicalF Γ β (shiftedMark (β^2/4) 0 D))
    {η : ℝ→ProbabilityMeasure ℝ} (f : actualForward hg hb (shiftedMark (β^2/4) 0 D) α η) :
    ∀ᵐ v ∂clock2,D v-z.val=
      ∫ y,r102RingConnected Γ β (y/β)
        (r102OrdinaryMark β (r102PhysicalMarkedResidualField hb 0 D z.val)) v
        ∂(η z.val).toMeasure := by
  filter_upwards [ret.2.2.2.1,ae_clock] with v e hv
  have h := thermal_connected hg ret a price f (clock_duration hb hv.1) (clock_duration hb hv.2)
  change profile Γ hb w |β*v.1-β*v.2|=D v at e
  rw [e] at h
  simpa only [original_unmarked_thermal_connected_eq_current hg hb D z.val] using h

/-- A single genuine original attached scalar minimizing law whose top
is below its own physical half-circle lag has top zero. At every fixed
positive β in the actual capped interval (including critical field),
this gives the exact original unmarked base optimizer and contact at
the *literal* canonical RateP diagonal. No original same-D or clock
identification premise, and no comparison to the grouped scalar S. -/
theorem original_literal_base_of_one_attached_midpoint
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ β : ℝ}
    (prior : RateP Γ μ) (hg : 1<Γ) (hCap : CappedPhysicalLine μ) {hb : 0<β}
    {N : ℕ→ℕ} {ρ : ProbabilityMeasure CloneRetained} {x : CloneRetained} {j : ℕ} {w : GridSpace β}
    (hAt : physicalAt (zero_lt_one.trans hg).le hb N ρ x j w)
    (α : Measure ↥Band) [IsProbabilityMeasure α] (z : ↥Band)
    (a : AdmissibleTop hb (x.1 (j,j)) α z)
    (price : continuumPrice Γ β (shiftedMark (β^2/4) 0 (x.1 (j,j))) α =
      physicalF Γ β (shiftedMark (β^2/4) 0 (x.1 (j,j))))
    (mid : z.val≤profile Γ hb w (β/2)) :
    let c := physicalCircleDepthSup prior (zero_lt_one.trans hg) β
    z.val=0 ∧ ∃ D : Kern, (fun y : ℝ×ℝ=>c |β*y.1-β*y.2|)=ᵐ[clock2] D ∧
      x.1 (j,j)=D ∧ D∈optimizerSet β (physicalF Γ β) 0 ∧
      ringFree Γ β (ringField β 1 D)≤physicalF Γ β (ringField β 1 D) := by
  let hΓ : 0<Γ := zero_lt_one.trans hg
  let D := x.1 (j,j)
  let X := shiftedMark (β^2/4) 0 D
  let q := z.val
  let J := r102PhysicalMarkedResidualField hb 0 D q
  obtain ⟨H,tH,pH,eH,_,hH⟩ := original_retained_periodic_dyad hΓ.le hb hAt.2.1
  let R := fun t=>max 0 (H t-q)
  let T := fun t=>H t-q
  have h0 : ∀ᵐ v ∂clock2,q≤D v := uMid_retained_mark_floor_ae hAt.2.1 mid
  obtain ⟨hJ,hR⟩ := uMid_residual_dyad hb hH h0
  have nR (t : ℝ) : 0≤R t := le_max_left _ _
  have tT : Tame T := ⟨tH.1.sub measurable_const,tH.2.choose+|q|,fun t=>by
    change |H t-q|≤_
    have h : |H t-q|≤|H t|+|q| := by
      simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le (H t) 0 q
    exact h.trans (add_le_add (tH.2.choose_spec t) (le_refl |q|))⟩
  have tR : Tame R := ⟨measurable_const.max tT.1,tT.2.choose,fun t=>by
    rw [abs_of_nonneg (nR t)]
    exact max_le ((abs_nonneg _).trans (tT.2.choose_spec t))
      ((le_abs_self _).trans (tT.2.choose_spec t))⟩
  have pR : Function.Periodic R β := fun t=>by simp only [R,pH t]
  have pT : Function.Periodic T β := fun t=>by simp only [T,pH t]
  have eR : Function.Even R := fun t=>by simp only [R,eH t]
  have fieldEq : X-(β^2*q/2) • probeMark hb 0=r102OrdinaryMark β J := by
    rw [r102_residual_field_corrected_mark hb 0 D q,smul_smul,
      show β^2/2*q=β^2*q/2 by ring]
  obtain ⟨η,hη⟩ := construct_forward hΓ.le hb X α
  have hAvg : ∀ᵐ v ∂clock2,r102CircleDyad β R v =
      ∫ y,r102RingConnected Γ β (y/β) (r102OrdinaryMark β J) v ∂(η q).toMeasure := by
    filter_upwards [hR,hH,original_unmarked_terminal_average_of_retained hΓ.le hb hAt.2.1 a price hη]
      with v r h m
    change H (β*(v.1-v.2))=D v at h
    change r102CircleDyad β R v=H (β*(v.1-v.2))-q at r
    rw [r,h,m]
  have hmass : (∫ t in 0..β,R t)≤1 := by
    rw [←uMid_dyad_mass hb tR pR,integral_congr_ae hR,uMid_dyad_mass hb tT pT]
    exact (r102_actual_marked_literal_residual_mass hΓ.le hb pH hH
      hAt.2.1.2.2.1 a hη price).2
  let C := physicalCircleDepthSup prior hΓ β
  obtain ⟨cCont,cPer,cEven,cPos,cAbs⟩ := original_literal_circle_true_periodic_even prior hΓ hb
  have tC : Tame C := ⟨cCont.measurable,1,cAbs⟩
  obtain ⟨L,hL,_,hLfix⟩ := original_literal_rateP_circle_marked_kernel prior hΓ hb
    (originalReplayFreeClockNormalization hΓ.le hb)
  have hBase : r102RingCov Γ β (r102OrdinaryMark β L) =ᵐ[clock2] r102CircleDyad β C := by
    rw [←uMid_ringField_eq_ordinary]
    exact hLfix.trans hL.symm
  obtain ⟨_,_,_,_,_,_,_,hCircle,_,_,_⟩ := (original_capped_canonical_cold_at prior hg hCap).canonical
  have hχ : (∫ t in 0..β,C t)<1 := by
    dsimp only [C]
    rw [original_canonical_circle_ordinary_mass prior hΓ hb]
    exact hCircle β hb
  obtain ⟨U,u0,u1,us⟩ := original_unmarked_actual_strict_slope_of_same_terminal_average hΓ hb X q
    (η q).toMeasure tC tR cPer pR cEven eR cPos nR hJ hL fieldEq hBase hAvg hχ hmass
  have hZero : q=0 := selected_strict_zero hΓ.le hb a (actual_heat_flow hη a)
    (forward_minimizer hη a price.le) u0 u1 us
  exact ⟨hZero,original_rateP_base_at_capped_field_of_attached_zero_top prior hg hCap hAt
    ⟨α,inferInstance,z,a,hZero,price⟩⟩

end SK
#print axioms SK.original_folded_physical_midpoint_floor
#print axioms SK.original_unmarked_thermal_connected_eq_current
#print axioms SK.original_unmarked_terminal_average_of_retained
#print axioms SK.original_literal_base_of_one_attached_midpoint
