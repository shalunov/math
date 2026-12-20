module
public import SKStationarity

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {S T : Finset (Fin n)}

def reduced (g : Sample n) := potential (fun p => coupling p g)

theorem tape_shift (g : Sample n) (Γ β s : ℝ) (x : Cube n) (k : ℕ) (w : Tape n k) :
    dyWeight (energy g) Γ β s x k w = Real.exp ((s-β)*offset g) *
      dyWeight (reduced g) Γ β s x k w := by
  induction k generalizing x s with
  | zero =>
    simp only [dyWeight,stay,decomposition,reduced,←Real.exp_add]
    ring_nf
  | succ k ih =>
    rw [dyWeight,dyWeight]
    let z : Fin n × ℝ × Tape n k := w
    split
    · rw [ih,stay,stay,decomposition]
      have e (v : ℝ) : Real.exp ((s-v)*(reduced g x + offset g)) *
          Real.exp ((v-β)*offset g) =
          Real.exp ((s-β)*offset g) * Real.exp ((s-v)*reduced g x) := by
        rw [←Real.exp_add,←Real.exp_add];ring_nf
      unfold reduced at *
      linear_combination (Γ * dyWeight (potential (fun p => coupling p g)) Γ β z.2.1
        (flip z.1 x) k z.2.2) * e z.2.1
    · rw [mul_zero]

def offsetCost (g : Sample n) (β : ℝ) := ENNReal.ofReal (Real.exp ((0-β)*offset g))

theorem batch_shift (g : Sample n) (Γ β : ℝ) (x : Cube n) (k : ℕ) :
    batch (energy g) Γ β x k = offsetCost g β • batch (reduced g) Γ β x k := by
  have h : closedWeight (energy g) Γ β x k =
      offsetCost g β • closedWeight (reduced g) Γ β x k := by
    funext w
    simp only [closedWeight,Pi.smul_apply,smul_eq_mul,tape_shift,offsetCost]
    split
    · exact ENNReal.ofReal_mul (Real.exp_pos _).le
    · simp
  rw [batch,batch,h,withDensity_smul _ (closed_meas _ _ _ _ _),Measure.map_smul _ (measurable_record x k).aemeasurable]

theorem mass_shift (g : Sample n) (Γ β : ℝ) :
    loopMass (energy g) Γ β = offsetCost g β • loopMass (reduced g) Γ β := by
  ext s hs
  simp only [loopMass,fromStart,Measure.sum_apply _ hs,batch_shift,Measure.smul_apply,
    smul_eq_mul,ENNReal.tsum_mul_left]

theorem original_path_law (g : Sample n) {Γ β : ℝ} (hg : 0 ≤ Γ) (hb : 0 ≤ β) :
    gibbsLoops (energy g) Γ β = gibbsLoops (reduced g) Γ β := by
  have h := congrArg (fun μ : Measure (History n) => μ Set.univ) (mass_shift g Γ β)
  simp only [Measure.smul_apply,smul_eq_mul,partition_mass _ hg hb] at h
  have hn : offsetCost g β ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hf : offsetCost g β ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [gibbsLoops,gibbsLoops,ENNReal.ofReal_inv_of_pos (partition_pos _ _),
    ENNReal.ofReal_inv_of_pos (partition_pos _ _),h,mass_shift,smul_smul,
    ENNReal.mul_inv (.inl hn) (.inl hf),mul_comm (offsetCost g β)⁻¹,mul_assoc,
    ENNReal.inv_mul_cancel hn hf,mul_one]

theorem original_stationarity {Γ β h d : ℝ} (hg : 0 ≤ Γ) (hd : 0 < d) (hh : 0 ≤ h)
    (he : h+d < β) :
    Tendsto (fun n => ∫ g : Sample n, (∫ p, |sampleY p h d - sampleY p 0 d|^2
      ∂gibbsLoops (energy g) Γ β) ∂disorder n) atTop (𝓝 0) := by
  simp only [sq_abs,original_path_law _ hg (by linarith : 0 ≤ β)]
  exact disorder_stationarity hg hd hh he

-- REPORTS
end SK
end
end
#check SK.tape_shift
#print axioms SK.tape_shift
#check SK.batch_shift
#print axioms SK.batch_shift
#check SK.mass_shift
#print axioms SK.mass_shift
#check SK.original_path_law
#print axioms SK.original_path_law
#check SK.original_stationarity
#print axioms SK.original_stationarity
