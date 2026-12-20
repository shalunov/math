module
public import SKLeftComparison

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ : ℝ}
variable {K D : Kern} {δ ε : ℝ}

theorem left_secants (hg : 0 ≤ Γ) (hb : 0 < β)
    (d : D ∈ optimizerSet β (physicalF Γ β) 0)
    (l : ringFree Γ β (ringField β 1 D) ≤ physicalF Γ β (ringField β 1 D))
    {M : ℝ} (s : ∃ᶠ t in 𝓝[<] (1:ℝ), ∃ Y ∈ ampCenters Γ β t, ‖Y-D‖ ≤ M*|t-1|)
    {a : ℝ} (ha : a < β^2/2 * ‖D‖^2) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ a < slope (ampLimit Γ β) 1 t := by
  let B := β^2/2*M+β^2*‖D‖
  have r : Tendsto (fun t : ℝ => 1-t) (𝓝[<] 1) (𝓝 0) := by
    simpa using (((tendsto_id (x:=𝓝 (1:ℝ))).const_sub 1).mono_left
      (nhdsWithin_le_nhds (s:=Set.Iio (1:ℝ))))
  have p := (scale_deriv β).tendsto_slope.mono_left (nhdsLT_le_nhdsNE 1)
  have z := (p.mul_const (‖D‖^2)).sub (r.const_mul (2*B^2))
  rw [mul_zero,sub_zero] at z
  have u := r.const_mul B
  rw [mul_zero] at u
  have k : ∀ᶠ t in 𝓝[<] (1:ℝ), 0 < t :=
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)
  obtain ⟨t,⟨Y,q,m⟩,ht,i,j,w⟩ := (s.and_eventually (k.and (eventually_mem_nhdsWithin.and
    ((u.eventually (gt_mem_nhds zero_lt_one)).and (z.eventually (lt_mem_nhds ha)))))).exists
  exact ⟨t,ht,i,w.trans_le (contact_secant hg hb d l ht i q (field_lip β ht i m) j.le)⟩

theorem left_difference (hg : 0 ≤ Γ) (hb : 0 < β)
    (d : D ∈ optimizerSet β (physicalF Γ β) 0)
    (l : ringFree Γ β (ringField β 1 D) ≤ physicalF Γ β (ringField β 1 D))
    {M : ℝ} (s : ∃ᶠ t in 𝓝[<] (1:ℝ), ∃ Y ∈ ampCenters Γ β t, ‖Y-D‖ ≤ M*|t-1|) :
    ∀ x : ℝ, x < ‖D‖^2 → ∀ᶠ n in atTop, x < diagonalMoment Γ β n - pairMoment Γ β 1 n := by
  intro x h
  have p : 0 < β^2/2 := by positivity
  obtain ⟨t,a,b,q⟩ := left_secants hg hb d l s (mul_lt_mul_of_pos_left h p)
  filter_upwards [eventually_gt_atTop 0,(amp_slope_limit hg hb a b.ne).eventually
    (lt_mem_nhds q)] with n hn j
  change β^2/2*x < slope (ampPress n Γ β) 1 t at j
  rw [slope_comm] at j
  have r := j.trans_le ((amp_convex hg hb n).slope_le_deriv (Set.mem_univ _) (Set.mem_univ _)
    b (amplitude_derivative hg hb hn 1).differentiableAt)
  rw [(amplitude_derivative hg hb hn 1).deriv,mul_one,one_sameMoment] at r
  exact (mul_lt_mul_iff_right₀ p).mp r

theorem left_moment_floor (hg : 0 ≤ Γ) (hb : 0 < β)
    (d : D ∈ optimizerSet β (physicalF Γ β) 0)
    (l : ringFree Γ β (ringField β 1 D) ≤ physicalF Γ β (ringField β 1 D))
    {M : ℝ} (s : ∃ᶠ t in 𝓝[<] (1:ℝ), ∃ Y ∈ ampCenters Γ β t, ‖Y-D‖ ≤ M*|t-1|) : MomentFloor Γ β D := by
  intro x h
  filter_upwards [left_difference hg hb d l s x h] with n a
  exact a.trans_le (sub_le_self _ (pair_nonnegative ..))

-- REPORTS
end SK
end
end
#check SK.left_secants
#print axioms SK.left_secants
#check SK.left_difference
#print axioms SK.left_difference
#check SK.left_moment_floor
#print axioms SK.left_moment_floor
