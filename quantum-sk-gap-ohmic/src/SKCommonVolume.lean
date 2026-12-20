module
public import SKPowerPrice

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ γ : ℝ} {a : ℕ → ℝ} {K D : Kern}

abbrev Combined (n : ℕ) := Sample n × PowerDraw n
def combinedLaw (n : ℕ) := (disorder n).prod (powerLaw n)
instance (n : ℕ) : IsProbabilityMeasure (combinedLaw n) := by unfold combinedLaw;infer_instance

def commonVolume (Γ β γ : ℝ) (a : ℕ → ℝ) (X : Kern) (z : Combined n) :=
  ∫ p, pathWeight β 1 (-(β^2/4)) X z.1 p * Real.exp (commonTilt β γ a z.2 p)
    ∂freeLoops n Γ β

def commonPressure (n : ℕ) (Γ β γ : ℝ) (a : ℕ → ℝ) (X : Kern) :=
  (∫ z, Real.log (commonVolume Γ β γ a X z) ∂combinedLaw n) / n

theorem common_volume_meas (hg : 0 ≤ Γ) (hb : 0 < β) (n : ℕ) (γ : ℝ) (a : ℕ → ℝ) (X : Kern) :
    Measurable (commonVolume (n:=n) Γ β γ a X) := by
  have := free_prob hg hb n
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  apply Measurable.stronglyMeasurable
  change Measurable (fun z : Combined n × History n =>
    pathWeight β 1 (-(β^2/4)) X z.1.1 z.2 * Real.exp (commonTilt β γ a z.1.2 z.2))
  apply Measurable.mul ((weight_joint n β 1 (-(β^2/4)) X).comp
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  apply Measurable.exp
  unfold commonTilt commonTerm tensorSource tensorForm multiCoeff
  refine measurable_const.mul (Measurable.tsum fun k => measurable_const.mul ?_)
  refine Finset.measurable_fun_sum _ fun u _ => Measurable.mul ?_ (by fun_prop)
  exact Finset.measurable_fun_prod _ fun j _ =>
    ((mean_tame β (u j)).1.comp measurable_snd).div_const _

def logShift (Γ β γ : ℝ) (a : ℕ → ℝ) (X : Kern) (z : Combined n) :=
  Real.log (commonVolume Γ β γ a X z) - Real.log (volumeZ Γ β 1 (-(β^2/4)) X z.1)

theorem log_shift_cost (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (ha : ∀ k, a k ∈ Set.Icc (1:ℝ) 2) (γ : ℝ) (X : Kern) :
    ∀ᵐ z ∂combinedLaw n, |logShift Γ β γ a X z| ≤ seriesCap γ z.2 := by
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ:=disorder n)).ae (common_average hn).1] with z h
  have := corrected_prob hg hb X z.1
  have r (p : History n) : |commonTilt β γ a z.2 p| ≤ seriesCap γ z.2 :=
    (common_price hn a ha z.2 h β γ p).2
  have t : Tame (commonTilt β γ a z.2) := ⟨common_meas β γ a z.2,_,r⟩
  have m := log_expo_bound (μ:=correctedLaw Γ β X z.1) t r
  have p := expo_pos (μ:=correctedLaw Γ β X z.1) t
  rw [expoZ,correctedLaw,bath_integral hg hb] at m p
  have q := volume_pos hg hb 1 (-(β^2/4)) X z.1
  rw [Real.log_div (div_ne_zero_iff.mp p.ne').1 q.ne'] at m
  exact m

-- REPORTS
end SK
end
end
#check SK.common_volume_meas
#print axioms SK.common_volume_meas
#check SK.log_shift_cost
#print axioms SK.log_shift_cost
