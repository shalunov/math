module
public import SKR102RingDyadLebowitz
public import SKR102LocalPressureGrowth

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Finset Set ProbabilityTheory Micro
open scoped ENNReal NNReal Classical
namespace SK

theorem r102_integrable_bounded_mul {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {f g : A→ℝ} (hf : Integrable f μ) (mg : Measurable g) {C : ℝ}
    (b : ∀ a, |g a|≤C) : Integrable (fun a=>f a*g a) μ := by
  apply (hf.abs.mul_const C).mono' (hf.aestronglyMeasurable.mul mg.aestronglyMeasurable)
  refine Eventually.of_forall fun a=>?_
  change ‖f a*g a‖≤ |f a| * C
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (b a) (abs_nonneg _)

theorem r102_kern_L1 (H : Kern) : Integrable (fun u=>H u) clock2 :=
  (Lp.memLp H).integrable (by norm_num)

theorem r102_mark_equals_dyad_integral (β : ℝ) (H : Kern) (p : History 1) :
    localMark β H p = ∫ y, H y*crossQ β p p y ∂clock2 := by
  simp only [localMark,Nat.cast_one,one_mul,test_repr]

variable {Γ β : ℝ}

theorem r102_ring_mark_mean_Fubini (hg : 0 ≤ Γ) (hb : 0 < β) (K H : Kern) :
    expoE (freeLoops 1 Γ β) (localMark β K) (localMark β H) =
      ∫ w, H w*r102RingCov Γ β K w ∂clock2 := by
  let μ := freeLoops 1 Γ β
  let ν := μ.tilted (localMark β K)
  have := free_prob hg hb 1
  have : IsProbabilityMeasure ν := isProbabilityMeasure_tilted
    (tame_int (μ:=μ) (tame_exp (local_tilt_tame β K 1)))
  let g : History 1 × (ℝ×ℝ) → ℝ := fun z=>H z.2*crossQ β z.1 z.1 z.2
  have h0 : Integrable (fun z : History 1 × (ℝ×ℝ) => H z.2) (ν.prod clock2) := by
    simpa only [one_mul] using (integrable_const (1:ℝ) (μ:=ν)).mul_prod (r102_kern_L1 H)
  have hi : Integrable g (ν.prod clock2) :=
    r102_integrable_bounded_mul h0 (cross_joint 1 β) (fun z=>cross_cap β z.1 z.1 z.2)
  calc
    _ = ∫ p, localMark β H p ∂ν := (expo_mean_eq_tilted_integral _ _).symm
    _ = ∫ p, ∫ w, H w*crossQ β p p w ∂clock2 ∂ν := by simp_rw [r102_mark_equals_dyad_integral]
    _ = ∫ w, ∫ p, H w*crossQ β p p w ∂ν ∂clock2 := integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      refine Eventually.of_forall fun w=>?_
      change (∫ p, H w*crossQ β p p w ∂ν) = H w*r102RingCov Γ β K w
      rw [integral_const_mul]
      exact congrArg (H w * ·) (expo_mean_eq_tilted_integral _ _)

theorem r102_centered_dyad_expansion (hg : 0 ≤ Γ) (hb : 0 < β) (K : Kern) (u v : ℝ×ℝ) :
    let ν := (freeLoops 1 Γ β).tilted (localMark β K)
    (∫ p, (crossQ β p p u-r102RingCov Γ β K u)*
          (crossQ β p p v-r102RingCov Γ β K v) ∂ν) = r102RingDyadCov Γ β K u v := by
  let μ := freeLoops 1 Γ β
  let ν := μ.tilted (localMark β K)
  have := free_prob hg hb 1
  have : IsProbabilityMeasure ν := isProbabilityMeasure_tilted
    (tame_int (μ:=μ) (tame_exp (local_tilt_tame β K 1)))
  let A (p : History 1) := crossQ β p p u
  let B (p : History 1) := crossQ β p p v
  let a := r102RingCov Γ β K u
  let b := r102RingCov Γ β K v
  have ma : Measurable A :=
    Measurable.of_uncurry_right (f:=fun p y=>crossQ β p p y) (y:=u) (cross_joint 1 β)
  have mb : Measurable B :=
    Measurable.of_uncurry_right (f:=fun p y=>crossQ β p p y) (y:=v) (cross_joint 1 β)
  have ia : Integrable A ν := Integrable.of_bound ma.aestronglyMeasurable 1
    (Eventually.of_forall fun p=>by rw [Real.norm_eq_abs]; exact cross_cap β p p u)
  have ib : Integrable B ν := Integrable.of_bound mb.aestronglyMeasurable 1
    (Eventually.of_forall fun p=>by rw [Real.norm_eq_abs]; exact cross_cap β p p v)
  have ip : Integrable (fun p=>A p*B p) ν :=
    r102_integrable_bounded_mul ia mb (fun p=>cross_cap β p p v)
  have ea : ∫ p, A p ∂ν = a := expo_mean_eq_tilted_integral _ _
  have eb : ∫ p, B p ∂ν = b := expo_mean_eq_tilted_integral _ _
  change (∫ p, (A p-a)*(B p-b) ∂ν) = _
  have pe (p : History 1) : (A p-a)*(B p-b)=(A p*B p-b*A p)-a*B p+a*b := by ring
  simp_rw [pe]
  let AB := ((fun p=>A p*B p) - (fun x=> b*A x)) - (fun x=>a*B x)
  have iAB : Integrable AB ν := (ip.sub (ia.const_mul b)).sub (ib.const_mul a)
  change (∫ p, AB p+a*b ∂ν) = _
  rw [integral_add iAB (integrable_const _),integral_const,probReal_univ,one_smul]
  have v : (∫ p, AB p ∂ν) = (∫ p, A p*B p ∂ν)-b*(∫ p,A p ∂ν)-a*(∫ p,B p ∂ν) := by
    calc
      _ = (∫ p, A p*B p-b*A p ∂ν)-(∫ p, a*B p ∂ν) :=
        integral_sub (ip.sub (ia.const_mul b)) (ib.const_mul a)
      _ = _ := by rw [integral_sub ip (ia.const_mul b),integral_const_mul,integral_const_mul]
  rw [v,ea,eb,expo_mean_eq_tilted_integral]
  change _ = expoE μ (localMark β K) (fun p=>A p*B p)-a*b
  ring

/-- Exact centered-mark variance as a double-clock integral against the
actual covariance of two dyads of the same original tilted loop. -/
theorem r102_actual_dyad_variance_integral (hg : 0 ≤ Γ) (hb : 0 < β) (K H : Kern) :
    let μ := freeLoops 1 Γ β
    let ν := μ.tilted (localMark β K)
    let m := expoE μ (localMark β K) (localMark β H)
    (∫ p, (localMark β H p-m)^2 ∂ν) =
      ∫ w : (ℝ×ℝ)×(ℝ×ℝ), (H w.1*H w.2)*r102RingDyadCov Γ β K w.1 w.2 ∂clock2.prod clock2 := by
  let μ := freeLoops 1 Γ β
  let ν := μ.tilted (localMark β K)
  let c := r102RingCov Γ β K
  let Z : History 1 × (ℝ×ℝ) → ℝ := fun z=>crossQ β z.1 z.1 z.2-c z.2
  have := free_prob hg hb 1
  have : IsProbabilityMeasure ν := isProbabilityMeasure_tilted
    (tame_int (μ:=μ) (tame_exp (local_tilt_tame β K 1)))
  have zM : Measurable Z := (cross_joint 1 β).sub ((r102_ring_cov_meas hg hb K).comp measurable_snd)
  have zB (z : History 1 × (ℝ×ℝ)) : |Z z|≤2 := by
    have p := cross_cap β z.1 z.1 z.2
    have q := r102_ring_cov_abs_le_one hg hb K z.2
    change |crossQ β z.1 z.1 z.2-c z.2|≤2
    have h := abs_sub_le (crossQ β z.1 z.1 z.2) 0 (c z.2)
    simp only [sub_zero,zero_sub,abs_neg] at h
    exact h.trans (by linarith)
  let m := expoE μ (localMark β K) (localMark β H)
  let f (p : History 1) (u : ℝ×ℝ) := H u*Z (p,u)
  have ic : Integrable (fun w=>H w*c w) clock2 :=
    r102_integrable_bounded_mul (r102_kern_L1 H) (r102_ring_cov_meas hg hb K)
      (r102_ring_cov_abs_le_one hg hb K)
  have ie (p : History 1) : Integrable (fun w=>H w*crossQ β p p w) clock2 :=
    r102_integrable_bounded_mul (r102_kern_L1 H) (cross_meas β p p) (cross_cap β p p)
  have e (p : History 1) : localMark β H p-m = ∫ u, f p u ∂clock2 := by
    unfold m
    rw [r102_mark_equals_dyad_integral,r102_ring_mark_mean_Fubini hg hb K H,← integral_sub (ie p) ic]
    apply integral_congr_ae
    exact Eventually.of_forall (fun _=>by simp only [f,Z]; ring)
  let g (z : History 1 × ((ℝ×ℝ)×(ℝ×ℝ))) := (H z.2.1*H z.2.2)*
    (Z (z.1,z.2.1)*Z (z.1,z.2.2))
  have iH : Integrable (fun z : (ℝ×ℝ)×(ℝ×ℝ) => H z.1*H z.2) (clock2.prod clock2) :=
    (r102_kern_L1 H).mul_prod (r102_kern_L1 H)
  have i0 : Integrable (fun z : History 1 × ((ℝ×ℝ)×(ℝ×ℝ))=>H z.2.1*H z.2.2)
      (ν.prod (clock2.prod clock2)) := by
    simpa only [one_mul] using (integrable_const (1:ℝ) (μ:=ν)).mul_prod iH
  have ig : Integrable g (ν.prod (clock2.prod clock2)) := by
    apply r102_integrable_bounded_mul i0 ((zM.comp (measurable_fst.prodMk measurable_snd.fst)).mul
      (zM.comp (measurable_fst.prodMk measurable_snd.snd)))
    intro z
    change |Z (z.1,z.2.1)*Z (z.1,z.2.2)|≤4
    rw [abs_mul]
    exact (mul_le_mul (zB _) (zB _) (abs_nonneg _) (by norm_num : (0:ℝ)≤2)).trans_eq (by norm_num)
  have ep (p : History 1) : (localMark β H p-m)^2 = ∫ w, g (p,w) ∂clock2.prod clock2 := by
    rw [e,pow_two,← integral_prod_mul (f p) (f p)]
    apply integral_congr_ae
    exact Eventually.of_forall (fun _=>by simp only [f,g]; ring)
  change (∫ p, (localMark β H p-m)^2 ∂ν) = _
  simp_rw [ep]
  rw [integral_integral_swap ig]
  apply integral_congr_ae
  refine Eventually.of_forall fun w=>?_
  simp only [g]
  rw [integral_const_mul]
  exact congrArg (H w.1*H w.2*·) (r102_centered_dyad_expansion hg hb K w.1 w.2)

end SK
end
end
#print axioms SK.r102_integrable_bounded_mul
#print axioms SK.r102_kern_L1
#print axioms SK.r102_mark_equals_dyad_integral
#print axioms SK.r102_ring_mark_mean_Fubini
#print axioms SK.r102_centered_dyad_expansion
#print axioms SK.r102_actual_dyad_variance_integral
