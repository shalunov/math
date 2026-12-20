module
public import SKActionMeas

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ : ℝ}

def expG (β : ℝ) (g : Sample n) (p : History n) := ENNReal.ofReal (Real.exp (Gaction β g p))

theorem expG_meas (β : ℝ) (g : Sample n) : Measurable (expG β g) :=
  (G_meas β g).exp.ennreal_ofReal

theorem density_change (hg : 0 ≤ Γ) (hb : 0 < β) (g : Sample n) (x : Cube n) (k : ℕ) :
    closedWeight (energy g) Γ β x k =
      closedWeight 0 Γ β x k * (expG β g ∘ record x k) := by
  funext w
  simp only [Pi.mul_apply,Function.comp_apply,closedWeight]
  split
  · rw [expG,← ENNReal.ofReal_mul (density_nn hg _ _ _ _ _ _)]
    by_cases a : valid β 0 k w
    · rw [density_formula x a,density_formula x a,action_clock hb]
      simp [record,spinPath,trajectory]
    rw [density_support _ a,density_support _ a,zero_mul]
  simp


theorem batch_change (hg : 0 ≤ Γ) (hb : 0 < β) (g : Sample n) (x : Cube n) (k : ℕ) :
    batch (energy g) Γ β x k = (batch 0 Γ β x k).withDensity (expG β g) := by
  have h := expG_meas β g
  have a := measurable_record x k
  ext s hs
  rw [batch,density_change hg hb,withDensity_mul _ (closed_meas ..) (h.comp a),
    Measure.map_apply a hs,withDensity_apply _ (a hs),batch,withDensity_apply _ hs,
    setLIntegral_map hs h a];rfl

theorem mass_change (hg : 0 ≤ Γ) (hb : 0 < β) (g : Sample n) :
    loopMass (energy g) Γ β = (loopMass 0 Γ β).withDensity (expG β g) := by
  rw [loopMass,loopMass,withDensity_sum]
  apply congrArg Measure.sum
  funext x
  rw [fromStart,fromStart,withDensity_sum]
  exact congrArg Measure.sum (funext (batch_change hg hb g x))

def freeLoops (n : ℕ) (Γ β : ℝ) := gibbsLoops (0 : Cube n → ℝ) Γ β

theorem physical_tilt (hg : 0 ≤ Γ) (hb : 0 < β) (g : Sample n) :
    (freeLoops n Γ β).withDensity (expG β g) =
      ENNReal.ofReal (partition (basis (energy g) Γ) β / partition (basis (0 : Cube n → ℝ) Γ) β) •
        gibbsLoops (energy g) Γ β := by
  have u := partition_pos (basis (energy g) Γ) β
  have v := partition_pos (basis (0 : Cube n → ℝ) Γ) β
  rw [freeLoops,gibbsLoops,gibbsLoops,withDensity_smul_measure,← mass_change hg hb,
    smul_smul,← ENNReal.ofReal_mul (div_pos u v).le,
    show partition (basis (energy g) Γ) β / partition (basis (0 : Cube n → ℝ) Γ) β *
      (partition (basis (energy g) Γ) β)⁻¹ = (partition (basis (0 : Cube n → ℝ) Γ) β)⁻¹ by field_simp]

theorem free_partition (n : ℕ) (Γ β : ℝ) :
    partition (basis (0 : Cube n → ℝ) Γ) β = (2 * Real.cosh (β*Γ))^n := by
  have z : energy (0 : Sample n) = 0 := by ext;simp [energy]
  have t := partition_loop_limit (0 : Sample n) Γ β
  rw [z] at t
  apply tendsto_nhds_unique t
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  have e : meshZ (0 : Sample n) Γ β k = freeZ n Γ β := by
    rw [← base_sum n Γ β hk]
    simp [meshZ,original,actionD,z,pairing]
  rw [e,freeZ,Real.exp_nat_mul,← mul_pow,Real.cosh_eq]
  congr 1
  rw [mul_add,← Real.exp_add,show Γ*β + -2*Γ*β = -(β*Γ) by ring,
    show Γ*β = β*Γ by ring]
  ring

-- REPORTS
end SK
end
end
#check SK.expG_meas
#print axioms SK.expG_meas
#check SK.density_change
#print axioms SK.density_change
#check SK.batch_change
#print axioms SK.batch_change
#check SK.mass_change
#print axioms SK.mass_change
#check SK.physical_tilt
#print axioms SK.physical_tilt
#check SK.free_partition
#print axioms SK.free_partition
