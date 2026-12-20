module
public import SKScalarCovariance

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ : ℝ}
variable {K D : Kern} {δ ε : ℝ}

theorem scalar_moment_bound (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n) (t : ℝ) :
    pairMoment Γ β t n - staticMoment Γ β t n ∈ Set.Icc 0 (2*Γ*β/(3*n)) := by
  let f := fun g : Sample n => crossSiteSq Γ β t g - staticSite Γ β t g
  have i : Integrable f (disorder n) :=
    (pair_integrable hg hb hn t).sub (static_integrable hg hb t n)
  have a (g : Sample n) : f g ∈ Set.Icc 0 (2*Γ*β/(3*n)) := by
    have := coupled_prob hg hb t g
    have w : Tame (fun z : Replicas n => ‖Rblock β z.1 z.2‖^2) := by
      simp_rw [cross_norm]
      exact tame_avg (tame_sq (two_clock_tame β n)) clock2
    have e := scalar_error (energy (t • g)) hg hb hn
    change (∫ z, ‖Rblock β z.1 z.2‖^2 ∂(coupledLaw Γ β t g).prod (coupledLaw Γ β t g)) -
      staticSite Γ β t g ∈ _ at e
    rw [integral_prod _ (tame_int w)] at e
    exact e
  rw [pairMoment,staticMoment,← integral_sub (pair_integrable hg hb hn t) (static_integrable hg hb t n)]
  exact ⟨integral_nonneg fun g => (a g).1,(integral_mono i (integrable_const _)
    (fun g => (a g).2)).trans_eq (by simp)⟩

theorem scalar_moment_limit (hg : 0 ≤ Γ) (hb : 0 < β) (t : ℕ → ℝ) :
    Tendsto (fun n => pairMoment Γ β (t n) n - staticMoment Γ β (t n) n) atTop (𝓝 0) := by
  have u := (eventually_gt_atTop 0).mono fun n hn => scalar_moment_bound hg hb hn (t n)
  exact squeeze_zero' (u.mono fun _ h => h.1) (u.mono fun _ h => h.2)
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop
      (by norm_num : (0:ℝ)<3)))

theorem pair_zero_iff_static (hg : 0 ≤ Γ) (hb : 0 < β) (t : ℝ) :
    Tendsto (pairMoment Γ β t) atTop (𝓝 0) ↔ Tendsto (staticMoment Γ β t) atTop (𝓝 0) := by
  have r := scalar_moment_limit hg hb (fun _ => t)
  constructor
  · intro h
    simpa only [sub_sub_cancel,sub_self] using h.sub r
  · intro h
    simpa only [sub_add_cancel,add_zero] using r.add h

theorem amplitude_static_error (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n) :
    β^2/2*(diagonalMoment Γ β n - staticMoment Γ β 1 n) - deriv (ampPress n Γ β) 1 ∈
      Set.Icc 0 (Γ*β^3/(3*n)) := by
  rw [(amplitude_derivative hg hb hn 1).deriv,one_sameMoment,mul_one,← mul_sub,
    sub_sub_sub_cancel_left]
  obtain ⟨u,v⟩ := scalar_moment_bound hg hb hn 1
  exact ⟨mul_nonneg (by positivity) u,(mul_le_mul_of_nonneg_left v (by positivity :
    0 ≤ β^2/2)).trans_eq (by ring)⟩

-- REPORTS
end SK
end
end
#check SK.scalar_moment_bound
#print axioms SK.scalar_moment_bound
#check SK.scalar_moment_limit
#print axioms SK.scalar_moment_limit
#check SK.pair_zero_iff_static
#print axioms SK.pair_zero_iff_static
#check SK.amplitude_static_error
#print axioms SK.amplitude_static_error
