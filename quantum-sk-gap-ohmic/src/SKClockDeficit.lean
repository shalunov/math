module
public import SKProbeTrace

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ : ℝ}

def bench (t : ℝ) := t - t^2
def arcLoss (z : ℝ × ℝ) := bench |z.2-z.1|

theorem bench_int (u : ℝ) :
    ∫ x in (0:ℝ)..u, bench x = u^2/2 - u^3/3 := by
  unfold bench
  rw [intervalIntegral.integral_sub (f:=fun x : ℝ => x) (g:=fun x => x^2) (continuous_id.intervalIntegrable _ _)
    ((continuous_id.pow 2).intervalIntegrable _ _),integral_id,integral_pow]
  norm_num

theorem arc_slice (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
    ∫ v, arcLoss (u,v) ∂clock = 1/6 := by
  have c : Continuous (fun v => arcLoss (u,v)) := by unfold arcLoss bench;fun_prop
  have a : (∫ v in (0:ℝ)..u, arcLoss (u,v)) = ∫ v in (0:ℝ)..u, bench (u-v) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hu.1] at hx
    simp only [arcLoss,abs_of_nonpos (sub_nonpos.mpr hx.2),neg_sub]
  have b : (∫ v in u..(1:ℝ), arcLoss (u,v)) = ∫ v in u..(1:ℝ), bench (v-u) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hu.2] at hx
    simp only [arcLoss,abs_of_nonneg (sub_nonneg.mpr hx.1)]
  rw [clock,← intervalIntegral.integral_of_le zero_le_one,← intervalIntegral.integral_add_adjacent_intervals
    (c.intervalIntegrable 0 u) (c.intervalIntegrable u 1),a,b,intervalIntegral.integral_comp_sub_left bench,
    intervalIntegral.integral_comp_sub_right bench,sub_self,sub_zero,bench_int,bench_int]
  ring

theorem arc_int : Integrable arcLoss clock2 := by
  have m : Continuous arcLoss := by unfold arcLoss bench;fun_prop
  unfold clock2 clock
  rw [Measure.prod_restrict]
  exact (m.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

theorem arc_integral : ∫ z, arcLoss z ∂clock2 = 1/6 := by
  rw [integral_prod _ arc_int]
  have h : ∀ᵐ u ∂clock, u ∈ Icc (0:ℝ) 1 :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ e => Ioc_subset_Icc_self e
  exact (integral_congr_ae (h.mono fun u e => arc_slice u e)).trans (by simp)

theorem path_pair (d : Cube n → ℝ) (v : Cube n) (hg : 0 ≤ Γ)
    {a b : ℝ} (ha : a ∈ Icc 0 β) (hb : b ∈ Icc 0 β) :
    (∫ p, film v p a * film v p b ∂gibbsLoops d Γ β) = probeCorr d v Γ β |b-a| := by
  rcases le_total a b with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact film_formula d v hg ha.1 h hb.2
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h),← film_formula d v hg hb.1 h ha.2]
    exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm ..)

-- REPORTS
end SK
end
end
#check SK.bench_int
#print axioms SK.bench_int
#check SK.arc_slice
#print axioms SK.arc_slice
#check SK.arc_int
#print axioms SK.arc_int
#check SK.arc_integral
#print axioms SK.arc_integral
#check SK.path_pair
#print axioms SK.path_pair
