module
public import SKPhysicalArc

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ}

open Matrix
variable (d : Cube n → ℝ) {β Γ ℓ u : ℝ} {I : Set ℝ}

theorem mgf_real (hg : 0 ≤ Γ) (h : PhysicalArc β I ℓ) (u : ℝ) :
    (∫ p, Real.exp (u * Jumps I p) ∂gibbsLoops d Γ β) =
      (arcTrace d β ℓ Γ (Γ * Real.exp u)).re / partition (basis d Γ) β := by
  have e := congrArg Complex.re (interval_mgf d hg h u).2
  simpa using e

def partitionRatio (d : Cube n → ℝ) (Γ β u : ℝ) :=
  partition (basis d (Γ * Real.exp u)) β / partition (basis d Γ) β

theorem log_ratio (Γ β u : ℝ) (t : ℝ) :
    (partitionRatio d Γ β u) ^ (t/β) =
      Real.exp (t * (Real.log (partitionRatio d Γ β u) / β)) := by
  have hp : 0 < partitionRatio d Γ β u := div_pos (partition_pos _ _) (partition_pos _ _)
  rw [Real.rpow_def_of_pos hp];congr 1;ring

theorem mgf_holder (hg : 0 ≤ Γ) (hb : 0 < β) (h : PhysicalArc β I ℓ) (u : ℝ) :
    (∫ p, Real.exp (u * Jumps I p) ∂gibbsLoops d Γ β) ≤
      (partitionRatio d Γ β u) ^ (ℓ/β) := by
  have hp := partition_pos (basis d Γ) β
  have hp' := partition_pos (basis d (Γ * Real.exp u)) β
  rw [mgf_real d hg h,log_ratio d _ _ _,div_le_iff₀ hp]
  apply trace_comparison (basis d Γ) (basis d (Γ * Real.exp u)) hb (arc_length h).1 (arc_length h).2
  rw [mul_div_cancel₀ _ hb.ne',partitionRatio,Real.exp_log (div_pos hp' hp),div_mul_cancel₀ _ hp.ne']

theorem ratio_bound (hg : 0 ≤ Γ) (hb : 0 < β) (hl : 0 ≤ ℓ) (hu : 0 ≤ u) :
    (partitionRatio d Γ β u) ^ (ℓ/β) ≤ Real.exp (n*Γ*ℓ*(Real.exp u - 1)) := by
  have h := le_mul_of_one_le_right hg (Real.one_le_exp hu)
  have v := variation d h hb.le
  have hp := partition_pos (basis d Γ) β
  have hp' := partition_pos (basis d (Γ * Real.exp u)) β
  rw [log_ratio d _ _ _,Real.exp_le_exp,
    show (n:ℝ)*Γ*ℓ*(Real.exp u-1) = ℓ*((Γ*Real.exp u-Γ)*n) by ring]
  apply mul_le_mul_of_nonneg_left _ hl
  rw [div_le_iff₀ hb,mul_comm _ β,partitionRatio,Real.log_le_iff_le_exp (div_pos hp' hp),
    div_le_iff₀ hp]
  exact v

theorem physical_activity (hg : 0 ≤ Γ) (hb : 0 < β) (h : PhysicalArc β I ℓ) (hu : 0 ≤ u) :
    (∫ p, Real.exp (u * Jumps I p) ∂gibbsLoops d Γ β) ≤
      Real.exp (n*Γ*ℓ*(Real.exp u - 1)) :=
  (mgf_holder d hg hb h u).trans (ratio_bound d hg hb (arc_length h).1 hu)

theorem original_interval (g : Sample n) (hg : 0 ≤ Γ) (hb : 0 < β)
    (h : PhysicalArc β I ℓ) (hu : 0 ≤ u) :
    Integrable (fun p => Real.exp (u * Jumps I p)) (gibbsLoops (energy g) Γ β) ∧
    (↑(∫ p, Real.exp (u * Jumps I p) ∂gibbsLoops (energy g) Γ β):ℂ) =
      trace (energyExp (H g Γ) (-((β-ℓ:ℝ):ℂ)) *
        energyExp (H g (Γ * Real.exp u)) (-(ℓ:ℂ))) / partition (basis (energy g) Γ) β ∧
    (∫ p, Real.exp (u * Jumps I p) ∂gibbsLoops (energy g) Γ β) ≤
      (partitionRatio (energy g) Γ β u) ^ (ℓ/β) ∧
    (partitionRatio (energy g) Γ β u) ^ (ℓ/β) ≤ Real.exp (n*Γ*ℓ*(Real.exp u - 1)) :=
  ⟨(interval_mgf _ hg h u).1,(interval_mgf _ hg h u).2,mgf_holder _ hg hb h u,
    ratio_bound _ hg hb (arc_length h).1 hu⟩

-- REPORTS
end SK
end
end
#check SK.mgf_real
#print axioms SK.mgf_real
#check SK.log_ratio
#print axioms SK.log_ratio
#check SK.mgf_holder
#print axioms SK.mgf_holder
#check SK.ratio_bound
#print axioms SK.ratio_bound
#check SK.physical_activity
#print axioms SK.physical_activity
#check SK.original_interval
#print axioms SK.original_interval
