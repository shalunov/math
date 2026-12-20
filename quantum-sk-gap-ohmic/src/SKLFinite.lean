module
public import SKLRatio
public import SKClonePhysicalBridgeActualFinite

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral
open scoped ENNReal NNReal Classical BoundedContinuousFunction
namespace SK

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 400000
open ScalarCascade
variable {Γ β s q t u v a b m δ C : ℝ} {D : Kern} {hg : 0 < Γ} {hb : 0 < β}
variable {α : Measure ↥Band} [IsProbabilityMeasure α] {z : ↥Band}
variable {L : Kernel ℝ (History 1)} [IsMarkovKernel L]
variable {μ ν : Measure ℝ} {F : Filter ℕ} {w : ℕ → ℝ} {P : ℕ → Measure ℝ}

def lCut {Γ β : ℝ} (hg : 0 < Γ) (hb : 0 < β) (D : Kern) (α : Measure ↥Band)
    [IsProbabilityMeasure α] (s q u : ℝ) (k : ℕ) :=
  ((clonePhysicalEndpointLaw hg.le hb ((β^2/2) • D) α s q k u).bind
    (cloneOriginalTerminalKernel hg.le hb ((β^2/2) • D) (level k (clockIndex k q)))).map
      (timeMean β 0)

def lPanel {Γ β : ℝ} (hg : 0 < Γ) (hb : 0 < β) (D : Kern) (α : Measure ↥Band)
    [IsProbabilityMeasure α] (s q u : ℝ) (k : ℕ) :=
  clonePhysicalInversePartitionEndpoint hg.le hb D α s q k u

theorem l_therm_prob (hg : 0 < Γ) (hb : 0 < β) (D : Kern) (s u : ℝ) :
    IsProbabilityMeasure (meanThermal Γ hb D s u) := by
  have : IsProbabilityMeasure (thermalTilt Γ hb D s u) := by
    rw [thermal_identification hg.le];exact conditional_prob hg.le hb _ _ _
  exact ((Measure.isProbabilityMeasure_map_iff (mean_tame β 0).1.aemeasurable).2 inferInstance)

theorem l_product (n : ν ≤ lBase v u C) {Z : ℝ} (hZ : 0 < Z) (β s q m : ℝ) :
    ENNReal.ofReal (Real.exp (-β^2*q*m^2/2)) *
        (∫⁻ y, ENNReal.ofReal (Real.exp (y*m)) ∂ν) =
    ENNReal.ofReal (Real.exp (u*m-β^2*s*m^2/2) / Z) *
        ENNReal.ofReal (lRatio Z u (β^2*(q-s)) ν m) := by
  have e : (∫⁻ y, ENNReal.ofReal (Real.exp (y*m)) ∂ν) = ENNReal.ofReal (mgf id ν m) := by
    simp only [mgf,id_eq,mul_comm m]
    apply Eq.symm
    apply ofReal_integral_eq_lintegral_ofReal
    · simpa only [mul_comm m] using (l_base_exp _ _ _ m).mono_measure n
    · exact Eventually.of_forall fun _ => (Real.exp_pos _).le
  rw [e,← ENNReal.ofReal_mul (Real.exp_pos _).le,← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold lRatio
  rw [show -β^2*q*m^2/2 = (u*m-β^2*s*m^2/2) + (-u*m-β^2*(q-s)*m^2/2) by ring,
    Real.exp_add (u*m-β^2*s*m^2/2)]
  field_simp

theorem l_finite {k : ℕ} (hp : lPanel hg hb D α s q u k ≤ lBase v u C) :
    lCut hg hb D α s q u k =
      (meanThermal Γ hb D s u).withDensity (fun m => ENNReal.ofReal
        (lRatio (cloneThermalMeanPartition Γ β D s u) u (β^2*(level k (clockIndex k q)-s))
          (lPanel hg hb D α s q u k) m)) := by
  unfold lCut meanThermal
  rw [clone_original_cut_mean_laplace_density hg.le hb D,
    clone_native_thermal_mean_density hg.le hb D,
    ← withDensity_mul _ (by fun_prop)
      ((l_ratio_continuous hp _ _ _).measurable.ennreal_ofReal)]
  congr 1
  funext m
  exact l_product hp (clone_thermal_mean_partition_pos hg.le hb D s u) _ _ _ _

theorem l_finite_set {k : ℕ} (hp : lPanel hg hb D α s q u k ≤ lBase v u C)
    {S : Set ℝ} (hS : MeasurableSet S) :
    (lCut hg hb D α s q u k).real S =
      ∫ m in S, lRatio (cloneThermalMeanPartition Γ β D s u) u (β^2*(level k (clockIndex k q)-s))
          (lPanel hg hb D α s q u k) m ∂meanThermal Γ hb D s u := by
  have hZ := clone_thermal_mean_partition_pos hg.le hb D s u
  have := l_therm_prob hg hb D s u
  rw [l_finite hp,Measure.real_def,withDensity_apply _ hS,
    ← ofReal_integral_eq_lintegral_ofReal
      (l_integrable (μ:=meanThermal Γ hb D s u) (thermal_full_support hg hb D s u)
        (l_ratio_continuous hp _ _ _)).integrableOn
      (Eventually.of_forall (l_ratio_nonneg hZ _ _ _)), ENNReal.toReal_ofReal]
  exact integral_nonneg (l_ratio_nonneg hZ _ _ _)

-- REPORTS
end SK
end
end
#check SK.l_therm_prob
#print axioms SK.l_therm_prob
#check SK.l_product
#print axioms SK.l_product
#check SK.l_finite
#print axioms SK.l_finite
#check SK.l_finite_set
#print axioms SK.l_finite_set
