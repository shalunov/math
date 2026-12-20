module
public import SKReplicaMoment

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {m n : ℕ} {β Γ : ℝ}

theorem energy_scalar (l : ℝ) (g : Sample n) (x : Cube n) :
    energy (l • g) x = l * energy g x := by
  simp only [energy,Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum]
  ring

theorem amp_hamiltonian {l : ℝ} (hl : 0 < l) (g : Sample n) (Γ : ℝ) :
    ham (energy (l • g)) Γ = (l:ℂ) • ham (energy g) (Γ/l) := by
  have e : Micro.D (energy (l • g)) = (l:ℂ) • Micro.D (energy g) := by
    ext x y : 1
    by_cases h : x = y <;> simp [Micro.D,h,energy_scalar]
  have j : (l:ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  rw [ham,ham,smul_sub,e,smul_smul,Complex.ofReal_div,mul_div_cancel₀ _ j]

theorem amp_partition {l : ℝ} (hl : 0 < l) (g : Sample n) (Γ β : ℝ) :
    partition (basis (energy (l • g)) Γ) β = partition (basis (energy g) (Γ/l)) (l*β) := by
  apply Complex.ofReal_injective
  rw [← Z_trace,← Z_trace,energyExp,energyExp,amp_hamiltonian hl,smul_smul,Complex.ofReal_mul,
    neg_mul,mul_comm (β:ℂ)]

theorem amp_volume (hg : 0 ≤ Γ) (hb : 0 < β) {l : ℝ} (hl : 0 < l) (g : Sample n) :
    volumeZ Γ β l 0 0 g = volumeZ (Γ/l) (l*β) 1 0 0 g := by
  have x : volumeZ Γ β l 0 0 g = markedZ Γ β 0 (l • g) := by
    simp only [markedZ,volumeZ,pathWeight,one_mul,amp_action]
  change _ = markedZ _ _ _ _
  rw [x,marked_zero hg hb,marked_zero (div_nonneg hg hl.le) (mul_pos hl hb),
    amp_partition hl,show l*β*(Γ/l) = β*Γ by field_simp]

theorem amp_rescale (hg : 0 ≤ Γ) (hb : 0 < β) {l : ℝ} (hl : 0 < l) (n : ℕ) :
    ampPress n Γ β l = physicalPressure n (Γ/l) (l*β) 0 := by
  simp only [ampPress,physicalPressure,quenched,samplePressure,amp_volume hg hb hl]

def ampLimit (Γ β l : ℝ) := limUnder atTop (fun n => ampPress n Γ β l)

theorem amp_converges (hg : 0 ≤ Γ) (hb : 0 < β) {l : ℝ} (hl : 0 < l) :
    Tendsto (fun n => ampPress n Γ β l) atTop (𝓝 (ampLimit Γ β l)) := by
  obtain ⟨F,h⟩ := original_corrected_limit (div_nonneg hg hl.le) (mul_pos hl hb)
  have z : Tendsto (fun n => ampPress n Γ β l) atTop (𝓝 (envelope (l*β) F 0)) := by
    simp_rw [amp_rescale hg hb hl]
    exact marked_pressure_limit (div_nonneg hg hl.le) (mul_pos hl hb) h 0
  rw [ampLimit,z.limUnder_eq]
  exact z

-- REPORTS
end SK
end
end
#check SK.energy_scalar
#print axioms SK.energy_scalar
#check SK.amp_hamiltonian
#print axioms SK.amp_hamiltonian
#check SK.amp_partition
#print axioms SK.amp_partition
#check SK.amp_volume
#print axioms SK.amp_volume
#check SK.amp_rescale
#print axioms SK.amp_rescale
#check SK.amp_converges
#print axioms SK.amp_converges
