module
public import SKAmplitudeLimit

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {m n : ℕ} {β Γ : ℝ}

theorem amp_log_convex (hg : 0 ≤ Γ) (hb : 0 < β) (g : Sample n) (x y : ℝ)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (e : s+t = 1) :
    Real.log (volumeZ Γ β (s*x+t*y) 0 0 g) ≤
      s * Real.log (volumeZ Γ β x 0 0 g) + t * Real.log (volumeZ Γ β y 0 0 g) := by
  let Z := fun z => volumeZ Γ β z 0 0 g
  let w := fun z => pathWeight β z 0 0 g
  let M := s * Real.log (Z x) + t * Real.log (Z y)
  have b (z) (p : History n) :
      Real.exp (z * Gaction β g p - Real.log (Z z)) = w z p / Z z := by
    rw [Real.exp_sub,Real.exp_log (volume_pos hg hb ..)]
    simp [w,pathWeight,markTerm,Z]
  have u (p : History n) :
      w (s*x+t*y) p / Real.exp M ≤ s * (w x p/Z x) + t * (w y p/Z y) := by
    rw [← b,← b]
    have d := convexOn_exp.2 (Set.mem_univ (x * Gaction β g p - Real.log (Z x)))
      (Set.mem_univ (y * Gaction β g p - Real.log (Z y))) hs ht e
    simp only [smul_eq_mul] at d
    refine le_trans (le_of_eq ?_) d
    simp only [w,pathWeight,M,markTerm,inner_zero_left,zero_mul,add_zero,mul_zero,← Real.exp_sub]
    congr 1
    ring
  have d := integral_mono ((weight_int hg hb (s*x+t*y) 0 0 g).div_const (Real.exp M))
    ((((weight_int hg hb x 0 0 g).div_const (Z x)).const_mul s).add
      (((weight_int hg hb y 0 0 g).div_const (Z y)).const_mul t)) u
  simp only [Pi.add_apply] at d
  rw [integral_div,integral_add (((weight_int hg hb x 0 0 g).div_const _).const_mul s)
    (((weight_int hg hb y 0 0 g).div_const _).const_mul t),
    integral_const_mul,integral_const_mul,integral_div,integral_div] at d
  change Z (s*x+t*y) / Real.exp M ≤ s*(Z x/Z x) + t*(Z y/Z y) at d
  rw [div_self (volume_pos hg hb x 0 0 g).ne',div_self (volume_pos hg hb y 0 0 g).ne',
    mul_one,mul_one,e,div_le_one (Real.exp_pos _)] at d
  exact (Real.log_le_iff_le_exp (volume_pos hg hb ..)).mpr d

theorem amp_convex (hg : 0 ≤ Γ) (hb : 0 < β) (n : ℕ) : ConvexOn ℝ Set.univ (ampPress n Γ β) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ s t hs ht e
  simp only [ampPress,quenched,smul_eq_mul]
  rw [← integral_const_mul,← integral_const_mul,← integral_add
    ((pressure_int hg hb ..).const_mul _) ((pressure_int hg hb ..).const_mul _)]
  apply integral_mono (pressure_int hg hb ..)
    (((pressure_int hg hb ..).const_mul _).add ((pressure_int hg hb ..).const_mul _))
  intro g
  simp only [samplePressure,Pi.add_apply,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right (amp_log_convex hg hb _ _ _ hs ht e) (Nat.cast_nonneg _)

theorem amp_slope_limit (hg : 0 ≤ Γ) (hb : 0 < β) {x : ℝ} (hx : 0 < x) (h : x ≠ 1) :
    Tendsto (fun n => slope (ampPress n Γ β) 1 x) atTop (𝓝 (slope (ampLimit Γ β) 1 x)) := by
  simp only [slope_def_field]
  exact ((amp_converges hg hb hx).sub (amp_converges hg hb one_pos)).div
    tendsto_const_nhds (sub_ne_zero.mpr h)

theorem amp_derivative_pass (hg : 0 ≤ Γ) (hb : 0 < β) {d : ℝ}
    (h : HasDerivAt (ampLimit Γ β) d 1) :
    Tendsto (fun n => deriv (ampPress n Γ β) 1) atTop (𝓝 d) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have l := h.tendsto_slope.mono_left (nhdsLT_le_nhdsNE (a:=(1:ℝ)))
    obtain ⟨x,hx,p,q⟩ := ((l.eventually (lt_mem_nhds ha)).and
      ((show ∀ᶠ x in 𝓝[<] (1:ℝ), 0 < x from mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)).and
      (eventually_mem_nhdsWithin))).exists
    change x < 1 at q
    filter_upwards [eventually_gt_atTop 0,(amp_slope_limit hg hb p q.ne).eventually
      (lt_mem_nhds hx)] with n hn j
    change a < slope (ampPress n Γ β) 1 x at j
    rw [slope_comm] at j
    exact j.trans_le ((amp_convex hg hb n).slope_le_deriv (Set.mem_univ _) (Set.mem_univ _)
      q (amplitude_derivative hg hb hn 1).differentiableAt)
  · intro a ha
    have l := h.tendsto_slope.mono_left (nhdsGT_le_nhdsNE (a:=(1:ℝ)))
    obtain ⟨x,hx,q⟩ := ((l.eventually (gt_mem_nhds ha)).and eventually_mem_nhdsWithin).exists
    change 1 < x at q
    filter_upwards [eventually_gt_atTop 0,(amp_slope_limit hg hb (zero_lt_one.trans q) q.ne').eventually
      (gt_mem_nhds hx)] with n hn j
    exact ((amp_convex hg hb n).deriv_le_slope (Set.mem_univ _) (Set.mem_univ _)
      q (amplitude_derivative hg hb hn 1).differentiableAt).trans_lt j

-- REPORTS
end SK
end
end
#check SK.amp_log_convex
#print axioms SK.amp_log_convex
#check SK.amp_convex
#print axioms SK.amp_convex
#check SK.amp_slope_limit
#print axioms SK.amp_slope_limit
#check SK.amp_derivative_pass
#print axioms SK.amp_derivative_pass
