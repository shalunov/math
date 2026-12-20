module
public import SKR102RingCovMonotone

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {Γ β t : ℝ}

theorem r102_kern_square_distance (K L : Kern) :
    ‖K-L‖^2 = ∫ u, (K u-L u)^2 ∂clock2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub K L] with u h
  change (K-L) u = K u-L u at h
  change (K-L) u * (K-L) u = (K u-L u)^2
  rw [h,sq]

/-- On the unit clock, bounded pointwise-a.e. convergence is genuine
strong L² convergence, proved here with the exact quadratic norm. -/
theorem r102_bounded_ae_kern_limit {F : ℕ → Kern} {A : Kern}
    (hf : ∀ n, ∀ᵐ u ∂clock2, |F n u| ≤ 1) (ha : ∀ᵐ u ∂clock2, |A u| ≤ 1)
    (lim : ∀ᵐ u ∂clock2, Tendsto (fun n => F n u) atTop (𝓝 (A u))) :
    Tendsto F atTop (𝓝 A) := by
  have q : Tendsto (fun n => ‖F n-A‖^2) atTop (𝓝 (0:ℝ)) := by
    simp_rw [r102_kern_square_distance]
    have e : ∫ _ : ℝ × ℝ, (0:ℝ) ∂clock2 = 0 := integral_zero _ _
    rw [← e]
    apply tendsto_integral_of_dominated_convergence (fun _ => (4:ℝ))
    · intro n
      exact (((Lp.stronglyMeasurable (F n)).sub (Lp.stronglyMeasurable A)).measurable.pow_const
        2).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      filter_upwards [hf n,ha] with u a b
      have c : |F n u-A u| ≤ 2 := by
        have r := abs_sub_le (F n u) 0 (A u)
        simp only [sub_zero,zero_sub,abs_neg] at r
        linarith
      have d := pow_le_pow_left₀ (abs_nonneg _) c 2
      rwa [sq_abs,show (2:ℝ)^2=4 by norm_num,← Real.norm_of_nonneg (sq_nonneg _)] at d
    · filter_upwards [lim] with u h
      have s := (h.sub (tendsto_const_nhds (x:=A u))).pow 2
      simpa only [sub_self,zero_pow (by norm_num : 2≠0)] using s
  have r := (Real.continuous_sqrt.continuousAt.tendsto.comp q)
  rw [Real.sqrt_zero] at r
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact r.congr fun n => Real.sqrt_sq (norm_nonneg (F n-A))

def r102CanonicalRingMap (Γ β t : ℝ) (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) : Kern :=
  r102ExactCovKernel Γ β hg hb (ringField β t X)

theorem r102_canonical_map_ae (hg : 0 ≤ Γ) (hb : 0 < β) (t : ℝ) (X : Kern) :
    r102CanonicalRingMap Γ β t hg hb X =ᵐ[clock2] r102RingCov Γ β (ringField β t X) :=
  r102_exact_cov_kernel_ae hg hb _

theorem r102_canonical_map_mono (hg : 0 < Γ) (hb : 0 < β) (t : ℝ) {X Y : Kern}
    (hn : ∀ᵐ u ∂clock2, 0 ≤ X u) (ho : ∀ᵐ u ∂clock2, X u ≤ Y u) :
    ∀ᵐ u ∂clock2, r102CanonicalRingMap Γ β t hg.le hb X u ≤
      r102CanonicalRingMap Γ β t hg.le hb Y u := by
  let c := 2*circleScale β t
  have h0 : 0 ≤ c := by unfold c circleScale; positivity
  have n : ∀ᵐ u ∂clock2, 0 ≤ ringField β t X u := by
    filter_upwards [hn,Lp.coeFn_smul c X] with u h ex
    change ringField β t X u = c*X u at ex
    rw [ex]
    exact mul_nonneg h0 h
  have o : ∀ᵐ u ∂clock2, ringField β t X u ≤ ringField β t Y u := by
    filter_upwards [ho,Lp.coeFn_smul c X,Lp.coeFn_smul c Y] with u h ex ey
    change ringField β t X u = c*X u at ex
    change ringField β t Y u = c*Y u at ey
    rw [ex,ey]
    exact mul_le_mul_of_nonneg_left h h0
  exact r102_exact_cov_kernel_mono hg hb n o

theorem r102_canonical_amplitude_mono (hg : 0 < Γ) (hb : 0 < β) {X : Kern}
    (hn : ∀ᵐ u ∂clock2, 0 ≤ X u) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∀ᵐ u ∂clock2, r102CanonicalRingMap Γ β t hg.le hb X u ≤
      r102CanonicalRingMap Γ β 1 hg.le hb X u := by
  let a := 2*circleScale β t
  let b := 2*circleScale β 1
  have ha : 0 ≤ a := by unfold a circleScale; positivity
  have hle : a ≤ b := by
    have h : t^2 ≤ 1 := by simpa using pow_le_pow_left₀ ht0 ht1 2
    have q := mul_le_mul_of_nonneg_left h (sq_nonneg β)
    unfold a b circleScale
    simp only [one_pow,mul_one]
    linarith
  have n : ∀ᵐ u ∂clock2, 0 ≤ ringField β t X u := by
    filter_upwards [hn,Lp.coeFn_smul a X] with u h ex
    change ringField β t X u = a*X u at ex
    rw [ex]
    exact mul_nonneg ha h
  have o : ∀ᵐ u ∂clock2, ringField β t X u ≤ ringField β 1 X u := by
    filter_upwards [hn,Lp.coeFn_smul a X,Lp.coeFn_smul b X] with u h ex ey
    change ringField β t X u = a*X u at ex
    change ringField β 1 X u = b*X u at ey
    rw [ex,ey]
    exact mul_le_mul_of_nonneg_right hle h
  exact r102_exact_cov_kernel_mono hg hb n o

def r102CanonicalIterates (Γ β t : ℝ) (hg : 0 ≤ Γ) (hb : 0 < β) : ℕ → Kern
  | 0 => 0
  | n+1 => r102CanonicalRingMap Γ β t hg hb (r102CanonicalIterates Γ β t hg hb n)

theorem r102_canonical_monotone_chain (hg : 0 < Γ) (hb : 0 < β) (t : ℝ) {D : Kern}
    (d : ∀ᵐ u ∂clock2, 0 ≤ D u)
    (start : ∀ᵐ u ∂clock2, 0 ≤ r102CanonicalRingMap Γ β t hg.le hb (0:Kern) u)
    (upper : ∀ᵐ u ∂clock2, r102CanonicalRingMap Γ β t hg.le hb D u ≤ D u) :
    let F := r102CanonicalIterates Γ β t hg.le hb
    ∀ n, (∀ᵐ u ∂clock2, 0 ≤ F n u) ∧ (∀ᵐ u ∂clock2, F n u ≤ D u) ∧
      (∀ᵐ u ∂clock2, F n u ≤ F (n+1) u) := by
  dsimp only
  let F := r102CanonicalIterates Γ β t hg.le hb
  intro n
  induction n with
  | zero =>
    have h0 : F 0 = 0 := rfl
    have z : ∀ᵐ u ∂clock2, F 0 u=0 := by rw [h0]; exact Lp.coeFn_zero (E:=ℝ) (p:=2) (μ:=clock2)
    exact ⟨z.mono (fun _ hu => hu.symm ▸ le_rfl),
      (z.and d).mono (fun _ ⟨a,b⟩ => by rwa [a]),
      (z.and start).mono (fun _ ⟨a,b⟩ => by rw [a]; exact b)⟩
  | succ n ih =>
    obtain ⟨m,h,q⟩ := ih
    have u : ∀ᵐ u ∂clock2, F (n+1) u ≤ D u := by
      filter_upwards [r102_canonical_map_mono hg hb t m h,upper] with u a b
      exact a.trans b
    exact ⟨(m.and q).mono (fun _ ⟨a,b⟩ => a.trans b),u,r102_canonical_map_mono hg hb t m q⟩

theorem r102_canonical_iterates_point_bound (hg : 0 ≤ Γ) (hb : 0 < β) (t : ℝ) (n : ℕ) :
    ∀ᵐ u ∂clock2, |r102CanonicalIterates Γ β t hg hb n u| ≤ 1 := by
  cases n with
  | zero =>
    exact (Lp.coeFn_zero (E:=ℝ) (p:=2) (μ:=clock2)).mono (fun _ e => by
      change r102CanonicalIterates Γ β t hg hb 0 _ = 0 at e
      rw [e,abs_zero]; norm_num)
  | succ n =>
    filter_upwards [r102_canonical_map_ae hg hb t (r102CanonicalIterates Γ β t hg hb n)] with u e
    change |r102CanonicalRingMap Γ β t hg hb (r102CanonicalIterates Γ β t hg hb n) u| ≤ 1
    rw [e]
    exact r102_ring_cov_abs_le_one hg hb _ u

theorem r102_canonical_iterates_norm_bound (hg : 0 ≤ Γ) (hb : 0 < β) (t : ℝ) (n : ℕ) :
    ‖r102CanonicalIterates Γ β t hg hb n‖ ≤ 1 := by
  cases n with
  | zero => simp [r102CanonicalIterates]
  | succ n => exact r102_exact_cov_kernel_unit hg hb _

/-- Canonical monotone iteration below a real ring supersolution. The
strong L² limit is a true one-site ring covariance fixed point. This is
not a pressure-optimizer identification. -/
theorem r102_canonical_ring_fixed_below (hg : 0 < Γ) (hb : 0 < β) (t : ℝ) {D : Kern}
    (d : ∀ᵐ u ∂clock2, 0 ≤ D u)
    (start : ∀ᵐ u ∂clock2, 0 ≤ r102CanonicalRingMap Γ β t hg.le hb (0:Kern) u)
    (upper : ∀ᵐ u ∂clock2, r102CanonicalRingMap Γ β t hg.le hb D u ≤ D u) :
    ∃ Y : Kern, (∀ᵐ u ∂clock2, 0 ≤ Y u ∧ Y u ≤ D u) ∧
      Tendsto (r102CanonicalIterates Γ β t hg.le hb) atTop (𝓝 Y) ∧
        r102CanonicalRingMap Γ β t hg.le hb Y = Y := by
  let F := r102CanonicalIterates Γ β t hg.le hb
  let K := fun u : ℝ × ℝ => ⨆ n, F n u
  have chain := r102_canonical_monotone_chain hg hb t d start upper
  have q : ∀ᵐ u ∂clock2, ∀ n, 0 ≤ F n u ∧ F n u ≤ D u ∧ F n u ≤ F (n+1) u ∧ |F n u| ≤ 1 := by
    rw [ae_all_iff]
    intro n
    obtain ⟨a,b,c⟩ := chain n
    filter_upwards [a,b,c,r102_canonical_iterates_point_bound hg.le hb t n] with u a' b' c' d'
    exact ⟨a',b',c',d'⟩
  have lim : ∀ᵐ u ∂clock2, Tendsto (fun n => F n u) atTop (𝓝 (K u)) := by
    filter_upwards [q] with u h
    exact tendsto_atTop_ciSup (monotone_nat_of_le_succ (fun n => (h n).2.2.1))
      ⟨1,by rintro _ ⟨n,rfl⟩; exact (abs_le.mp (h n).2.2.2).2⟩
  have kb : ∀ᵐ u ∂clock2, 0 ≤ K u ∧ K u ≤ D u ∧ |K u| ≤ 1 := by
    filter_upwards [q,lim] with u h hu
    exact ⟨le_of_tendsto_of_tendsto' tendsto_const_nhds hu (fun n => (h n).1),
      le_of_tendsto_of_tendsto' hu tendsto_const_nhds (fun n => (h n).2.1),
      le_of_tendsto_of_tendsto' hu.abs tendsto_const_nhds (fun n => (h n).2.2.2)⟩
  have m : MemLp K 2 clock2 := MemLp.of_bound
    (Measurable.iSup (fun n => (Lp.stronglyMeasurable (F n)).measurable)).aestronglyMeasurable 1
    (kb.mono fun u h => by rw [Real.norm_eq_abs]; exact h.2.2)
  let Y := m.toLp K
  have yK : Y =ᵐ[clock2] K := m.coeFn_toLp
  have D0 : ∀ᵐ u ∂clock2, 0 ≤ Y u ∧ Y u ≤ D u ∧ |Y u| ≤ 1 := by
    filter_upwards [yK,kb] with u h a
    rwa [h]
  have conv : Tendsto F atTop (𝓝 Y) := r102_bounded_ae_kern_limit
    (r102_canonical_iterates_point_bound hg.le hb t) (D0.mono (fun _ h => h.2.2))
    (by filter_upwards [lim,yK] with u a b; rwa [b])
  refine ⟨Y,D0.mono (fun _ h => ⟨h.1,h.2.1⟩),conv,?_⟩
  have cm : Continuous (ringField β t) := by unfold ringField; fun_prop
  have markLim : Tendsto (fun n => ringField β t (F n)) atTop (𝓝 (ringField β t Y)) :=
    cm.continuousAt.tendsto.comp conv
  have hh : ∀ n, ‖ringField β t (F n)‖ ≤ ‖2*circleScale β t‖ := by
    intro n
    simp only [ringField,norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (r102_canonical_iterates_norm_bound hg.le hb t n)
  have seq : ∀ᵐ u ∂clock2, ∀ n,
      F (n+1) u = r102RingCov Γ β (ringField β t (F n)) u := by
    rw [ae_all_iff]
    exact fun n => r102_canonical_map_ae hg.le hb t (F n)
  apply Lp.ext
  filter_upwards [seq,r102_canonical_map_ae hg.le hb t Y,yK,lim] with u h e ey lu
  change r102CanonicalRingMap Γ β t hg.le hb Y u = Y u
  rw [e,ey]
  have a := r102_ring_cov_mark_limit hg.le hb markLim hh u
  have b := lu.comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique (a.congr (fun n => (h n).symm)) b

/-- In particular the strict base ring's own fixed point is a
supersolution for every weaker nonnegative amplitude. -/
theorem r102_canonical_fixed_below_base (hg : 0 < Γ) (hb : 0 < β) {D : Kern}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (d : ∀ᵐ u ∂clock2, 0 ≤ D u)
    (start : ∀ᵐ u ∂clock2, 0 ≤ r102CanonicalRingMap Γ β t hg.le hb (0:Kern) u)
    (base : r102CanonicalRingMap Γ β 1 hg.le hb D = D) :
    ∃ Y : Kern, (∀ᵐ u ∂clock2, 0 ≤ Y u ∧ Y u ≤ D u) ∧
      Tendsto (r102CanonicalIterates Γ β t hg.le hb) atTop (𝓝 Y) ∧
        r102CanonicalRingMap Γ β t hg.le hb Y = Y := by
  apply r102_canonical_ring_fixed_below hg hb t d start
  have q := r102_canonical_amplitude_mono hg hb d ht0 ht1
  simpa only [base] using q

end SK
end
end
#print axioms SK.r102_kern_square_distance
#print axioms SK.r102_bounded_ae_kern_limit
#print axioms SK.r102_canonical_map_ae
#print axioms SK.r102_canonical_map_mono
#print axioms SK.r102_canonical_amplitude_mono
#print axioms SK.r102_canonical_monotone_chain
#print axioms SK.r102_canonical_iterates_point_bound
#print axioms SK.r102_canonical_iterates_norm_bound
#print axioms SK.r102_canonical_ring_fixed_below
#print axioms SK.r102_canonical_fixed_below_base
