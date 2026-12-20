module
public import SKR102DyadVarianceIntegral

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Finset Set ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace SK

abbrev R102SquareClock := (ℝ×ℝ)×(ℝ×ℝ)

theorem r102_clock_pair_positive_ae : ∀ᵐ w ∂clock2,
    w.1∈Ioc (0:ℝ) 1 ∧ w.2∈Ioc (0:ℝ) 1 := by
  unfold clock2 clock
  rw [Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)

theorem r102_square_clock_positive_ae : ∀ᵐ w : R102SquareClock ∂clock2.prod clock2,
    (w.1.1∈Ioc (0:ℝ) 1 ∧ w.1.2∈Ioc (0:ℝ) 1) ∧
    (w.2.1∈Ioc (0:ℝ) 1 ∧ w.2.2∈Ioc (0:ℝ) 1) := by
  unfold clock2 clock
  simp only [Measure.prod_restrict]
  exact ae_restrict_mem ((measurableSet_Ioc.prod measurableSet_Ioc).prod
    (measurableSet_Ioc.prod measurableSet_Ioc))

/-- A two-coordinate Schur estimate expressed directly as a weighted
quadratic integral, with ae row and column hypotheses. -/
theorem r102_L2_abs_schur (H : Kern) (B : R102SquareClock→ℝ) (mB : Measurable B)
    (bB : ∀ w, |B w|≤1) (pB : ∀ᵐ w ∂clock2.prod clock2, 0≤B w) {d : ℝ}
    (rB : ∀ᵐ u ∂clock2, (∫ v, B (u,v) ∂clock2)≤d)
    (cB : ∀ᵐ v ∂clock2, (∫ u, B (u,v) ∂clock2)≤d) :
    (∫ w, (|H w.1| * |H w.2|)*B w ∂clock2.prod clock2) ≤ d*‖H‖^2 := by
  let f (u : ℝ×ℝ) := (H u)^2
  have mH : Measurable (fun u=>H u) := (Lp.stronglyMeasurable H).measurable
  have mf : Measurable f := mH.pow_const 2
  have fi : Integrable f clock2 := (memLp_two_iff_integrable_sq (Lp.memLp H).aestronglyMeasurable).mp (Lp.memLp H)
  have i0 : Integrable (fun w : R102SquareClock => |H w.1| * |H w.2|) (clock2.prod clock2) :=
    (r102_kern_L1 H).abs.mul_prod (r102_kern_L1 H).abs
  have i1 : Integrable (fun w : R102SquareClock=>f w.1) (clock2.prod clock2) := by
    simpa only [mul_one] using fi.mul_prod (integrable_const (1:ℝ) (μ:=clock2))
  have i2 : Integrable (fun w : R102SquareClock=>f w.2) (clock2.prod clock2) := by
    simpa only [one_mul] using (integrable_const (1:ℝ) (μ:=clock2)).mul_prod fi
  have j0 := r102_integrable_bounded_mul i0 mB bB
  have j1 := r102_integrable_bounded_mul i1 mB bB
  have j2 := r102_integrable_bounded_mul i2 mB bB
  have k1 : (∫ w : R102SquareClock,f w.1*B w ∂clock2.prod clock2) ≤ d*(∫ u,f u ∂clock2) := by
    rw [integral_prod _ j1,← integral_const_mul]
    apply integral_mono_ae j1.integral_prod_left (fi.const_mul _)
    filter_upwards [rB] with u h
    change (∫ v,f u*B (u,v) ∂clock2) ≤ d*f u
    rw [integral_const_mul,mul_comm d]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
  have k2 : (∫ w : R102SquareClock,f w.2*B w ∂clock2.prod clock2) ≤ d*(∫ v,f v ∂clock2) := by
    rw [integral_prod_symm _ j2,← integral_const_mul]
    apply integral_mono_ae j2.integral_prod_right (fi.const_mul _)
    filter_upwards [cB] with v h
    change (∫ u,f v*B (u,v) ∂clock2) ≤ d*f v
    rw [integral_const_mul,mul_comm d]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
  have q := integral_mono_ae j0 ((j1.add j2).div_const 2) (by
    filter_upwards [pB] with w hw
    have h : |H w.1| * |H w.2| ≤ (f w.1+f w.2)/2 := by
      unfold f
      nlinarith only [sq_nonneg (|H w.1|-|H w.2|),sq_abs (H w.1),sq_abs (H w.2)]
    change (|H w.1| * |H w.2|)*B w ≤ (f w.1*B w+f w.2*B w)/2
    have e := mul_le_mul_of_nonneg_right h hw
    linarith only [e])
  change (∫ w, (|H w.1| * |H w.2|)*B w ∂clock2.prod clock2)≤
    ∫ w,(f w.1*B w+f w.2*B w)/2 ∂clock2.prod clock2 at q
  rw [integral_div,integral_add j1 j2] at q
  have hn : (∫ u,f u ∂clock2)=‖H‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    refine Eventually.of_forall fun _=>?_
    simp [f,pow_two]
  rw [hn] at k1 k2
  linarith only [q,k1,k2]

variable {Γ β : ℝ}

set_option maxHeartbeats 400000 in
theorem r102_ring_dyad_cov_measurable (hg : 0≤Γ) (hb : 0<β) (K : Kern) :
    Measurable (Function.uncurry (r102RingDyadCov Γ β K)) := by
  have := free_prob hg hb 1
  let f1 (a : History 1 × R102SquareClock) : History 1 × (ℝ×ℝ) := (a.1,a.2.1)
  let f2 (a : History 1 × R102SquareClock) : History 1 × (ℝ×ℝ) := (a.1,a.2.2)
  have f1m : Measurable f1 := by unfold f1; fun_prop
  have f2m : Measurable f2 := by unfold f2; fun_prop
  have q1 := (cross_joint 1 β).comp f1m
  have q2 := (cross_joint 1 β).comp f2m
  have m : Measurable (fun w : R102SquareClock => expoE (freeLoops 1 Γ β) (localMark β K)
      (fun p=>crossQ β p p w.1 * crossQ β p p w.2)) := by
    unfold expoE
    apply Measurable.div_const
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_left
    exact (((local_tilt_tame β K 1).1.comp measurable_fst).exp.mul (q1.mul q2)).stronglyMeasurable
  have a := r102_ring_cov_meas hg hb K
  change Measurable (fun w : R102SquareClock =>
    expoE (freeLoops 1 Γ β) (localMark β K) (fun p=>crossQ β p p w.1 * crossQ β p p w.2)-
      r102RingCov Γ β K w.1*r102RingCov Γ β K w.2)
  exact m.sub ((a.comp measurable_fst).mul (a.comp measurable_snd))

theorem r102_ring_dyad_cov_abs_bound (hg : 0≤Γ) (hb : 0<β) (K : Kern) (y z : ℝ×ℝ) :
    |r102RingDyadCov Γ β K y z|≤2 := by
  have := free_prob hg hb 1
  let μ := freeLoops 1 Γ β
  have m (x : ℝ×ℝ) : Measurable (fun p : History 1=>crossQ β p p x) :=
    Measurable.of_uncurry_right (f:=fun p x=>crossQ β p p x) (y:=x) (cross_joint 1 β)
  have b (p : History 1) : |crossQ β p p y*crossQ β p p z|≤1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (cross_cap β p p z)).trans (cross_cap β p p y)
  have h : |expoE μ (localMark β K) (fun p=>crossQ β p p y*crossQ β p p z)|≤1 :=
    expo_bound (local_tilt_tame β K 1) ⟨(m y).mul (m z),1,b⟩ b
  have s : |r102RingCov Γ β K y*r102RingCov Γ β K z|≤1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (r102_ring_cov_abs_le_one hg hb K z)).trans
      (r102_ring_cov_abs_le_one hg hb K y)
  have q := abs_sub_le (expoE μ (localMark β K) (fun p=>crossQ β p p y*crossQ β p p z)) 0
    (r102RingCov Γ β K y*r102RingCov Γ β K z)
  simp only [sub_zero,zero_sub,abs_neg] at q
  exact q.trans (by linarith)

theorem r102_strict_ring_dyad_variance (hg : 0<Γ) (hb : 0<β) (K : Kern)
    (hK : ∀ᵐ y ∂clock2, 0≤K y) {c : ℝ→ℝ} (pc : Function.Periodic c β) (cn : ∀ r,0≤c r)
    {χ : ℝ} (hχ : 0≤χ) (mass : (∫ u in 0..β,c u)≤χ)
    (base : ∀ y : ℝ×ℝ, y.1∈Icc (0:ℝ) 1 → y.2∈Icc (0:ℝ) 1 →
      r102RingCov Γ β K y=r102CircleDyad β c y) :
    R102RingDyadVarianceBound Γ β K (2*(χ/β)^2) := by
  intro H
  change (∫ p, (localMark β H p-expoE (freeLoops 1 Γ β) (localMark β K) (localMark β H))^2
    ∂(freeLoops 1 Γ β).tilted (localMark β K))≤_
  rw [r102_actual_dyad_variance_integral hg.le hb K H]
  let C := r102RingCov Γ β K
  let B₁ (w : R102SquareClock) := C (w.1.1,w.2.1)*C (w.2.2,w.1.2)
  let B₂ (w : R102SquareClock) := C (w.1.1,w.2.2)*C (w.2.1,w.1.2)
  let d := χ/β
  have mC := r102_ring_cov_meas hg.le hb K
  have cB := r102_ring_cov_abs_le_one hg.le hb K
  have q1 : Measurable B₁ :=
    (mC.comp (measurable_fst.fst.prodMk measurable_snd.fst)).mul
      (mC.comp (measurable_snd.snd.prodMk measurable_fst.snd))
  have q2 : Measurable B₂ :=
    (mC.comp (measurable_fst.fst.prodMk measurable_snd.snd)).mul
      (mC.comp (measurable_snd.fst.prodMk measurable_fst.snd))
  have b1 (w : R102SquareClock) : |B₁ w|≤1 := by
    unfold B₁
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (cB _)).trans (cB _)
  have b2 (w : R102SquareClock) : |B₂ w|≤1 := by
    unfold B₂
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (cB _)).trans (cB _)
  have c0 {x z : ℝ} (hx : x∈Ioc (0:ℝ) 1) (hz : z∈Ioc (0:ℝ) 1) : 0≤C (x,z) := by
    change 0≤r102RingCov Γ β K (x,z)
    rw [base (x,z) (Ioc_subset_Icc_self hx) (Ioc_subset_Icc_self hz)]
    exact cn _
  have p1 : ∀ᵐ w ∂clock2.prod clock2, 0≤B₁ w := by
    filter_upwards [r102_square_clock_positive_ae] with w h
    exact mul_nonneg (c0 h.1.1 h.2.1) (c0 h.2.2 h.1.2)
  have p2 : ∀ᵐ w ∂clock2.prod clock2, 0≤B₂ w := by
    filter_upwards [r102_square_clock_positive_ae] with w h
    exact mul_nonneg (c0 h.1.1 h.2.2) (c0 h.2.1 h.1.2)
  have ae : ∀ᵐ r ∂clock,r∈Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  have row {x : ℝ} (hx : x∈Ioc (0:ℝ) 1) :
      0≤(∫ w,C (x,w) ∂clock) ∧ (∫ w,C (x,w) ∂clock)≤d := by
    refine ⟨integral_nonneg_of_ae (ae.mono fun _ h=>c0 hx h),?_⟩
    rw [show (∫ w,C (x,w) ∂clock)=∫ w,r102CircleDyad β c (x,w) ∂clock by
      apply integral_congr_ae
      exact ae.mono fun _ h=>base _ (Ioc_subset_Icc_self hx) (Ioc_subset_Icc_self h)]
    apply (le_div_iff₀ hb).mpr
    rw [mul_comm,r102_circle_row_mass hb pc]
    exact mass
  have col {x : ℝ} (hx : x∈Ioc (0:ℝ) 1) :
      0≤(∫ w,C (w,x) ∂clock) ∧ (∫ w,C (w,x) ∂clock)≤d := by
    refine ⟨integral_nonneg_of_ae (ae.mono fun _ h=>c0 h hx),?_⟩
    rw [show (∫ w,C (w,x) ∂clock)=∫ w,r102CircleDyad β c (w,x) ∂clock by
      apply integral_congr_ae
      exact ae.mono fun _ h=>base _ (Ioc_subset_Icc_self h) (Ioc_subset_Icc_self hx)]
    apply (le_div_iff₀ hb).mpr
    rw [mul_comm,r102_circle_col_mass hb pc]
    exact mass
  have d0 : 0≤d := div_nonneg hχ hb.le
  have r1 : ∀ᵐ u ∂clock2,(∫ v,B₁ (u,v) ∂clock2)≤d^2 := by
    filter_upwards [r102_clock_pair_positive_ae] with u h
    unfold B₁
    rw [integral_prod_mul (fun v=>C (u.1,v)) (fun v=>C (v,u.2)),pow_two]
    exact mul_le_mul (row h.1).2 (col h.2).2 (col h.2).1 d0
  have c1 : ∀ᵐ v ∂clock2,(∫ u,B₁ (u,v) ∂clock2)≤d^2 := by
    filter_upwards [r102_clock_pair_positive_ae] with v h
    unfold B₁
    rw [integral_prod_mul (fun u=>C (u,v.1)) (fun u=>C (v.2,u)),pow_two]
    exact mul_le_mul (col h.1).2 (row h.2).2 (row h.2).1 d0
  have r2 : ∀ᵐ u ∂clock2,(∫ v,B₂ (u,v) ∂clock2)≤d^2 := by
    filter_upwards [r102_clock_pair_positive_ae] with u h
    unfold B₂
    rw [show (fun v : ℝ×ℝ=>C (u.1,v.2)*C (v.1,u.2)) =
      (fun v : ℝ×ℝ=>C (v.1,u.2)*C (u.1,v.2)) by funext v; exact mul_comm _ _,
      integral_prod_mul (fun v=>C (v,u.2)) (fun v=>C (u.1,v)),pow_two]
    exact mul_le_mul (col h.2).2 (row h.1).2 (row h.1).1 d0
  have c2 : ∀ᵐ v ∂clock2,(∫ u,B₂ (u,v) ∂clock2)≤d^2 := by
    filter_upwards [r102_clock_pair_positive_ae] with v h
    unfold B₂
    rw [integral_prod_mul (fun u=>C (u,v.2)) (fun u=>C (v.1,u)),pow_two]
    exact mul_le_mul (col h.2).2 (row h.1).2 (row h.1).1 d0
  have e1 := r102_L2_abs_schur H B₁ q1 b1 p1 r1 c1
  have e2 := r102_L2_abs_schur H B₂ q2 b2 p2 r2 c2
  have i0 : Integrable (fun w : R102SquareClock=>H w.1*H w.2) (clock2.prod clock2) :=
    (r102_kern_L1 H).mul_prod (r102_kern_L1 H)
  have i1 : Integrable (fun w : R102SquareClock=>|H w.1| * |H w.2|) (clock2.prod clock2) :=
    (r102_kern_L1 H).abs.mul_prod (r102_kern_L1 H).abs
  have ii := r102_integrable_bounded_mul i0 (r102_ring_dyad_cov_measurable hg.le hb K)
    (fun w=>r102_ring_dyad_cov_abs_bound hg.le hb K w.1 w.2)
  have j1 := r102_integrable_bounded_mul i1 q1 b1
  have j2 := r102_integrable_bounded_mul i1 q2 b2
  have q := integral_mono_ae ii (j1.add j2) (by
    filter_upwards [r102_square_clock_positive_ae] with w h
    obtain ⟨a,b⟩ := r102_actual_ring_lebowitz hg hb K hK h.1.1 h.1.2 h.2.1 h.2.2
    change (H w.1*H w.2)*r102RingDyadCov Γ β K w.1 w.2 ≤
      (|H w.1| * |H w.2|)*B₁ w+(|H w.1| * |H w.2|)*B₂ w
    have e := mul_le_mul_of_nonneg_right (le_abs_self (H w.1*H w.2)) a
    rw [abs_mul] at e
    refine e.trans ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left b (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
  change (∫ w : R102SquareClock,(H w.1*H w.2)*r102RingDyadCov Γ β K w.1 w.2 ∂clock2.prod clock2) ≤
    (∫ w,(|H w.1| * |H w.2|)*B₁ w+(|H w.1| * |H w.2|)*B₂ w ∂clock2.prod clock2) at q
  rw [integral_add j1 j2] at q
  change _ ≤ (2*d^2)*‖H‖^2
  linarith only [q,e1,e2]

end SK
end
end
#print axioms SK.r102_clock_pair_positive_ae
#print axioms SK.r102_square_clock_positive_ae
#print axioms SK.r102_L2_abs_schur
#print axioms SK.r102_ring_dyad_cov_measurable
#print axioms SK.r102_ring_dyad_cov_abs_bound
#print axioms SK.r102_strict_ring_dyad_variance
