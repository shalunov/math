module
public import SKPerturbedBath

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ : ℝ}
variable {K D : Kern} {δ ε : ℝ}

def cavityAmp (n : ℕ) := Real.sqrt ((n:ℝ)/(n+1))
def cavityBath (Γ β : ℝ) (X : Kern) (g : Sample n) :=
  bathLaw Γ β (cavityAmp n) (-(cavityAmp n ^ 2*β^2/4)) X g

theorem cavity_amp_sq (n : ℕ) : cavityAmp n ^ 2 = n/((n:ℝ)+1) :=
  Real.sq_sqrt (by positivity)

theorem cavity_bounds (n : ℕ) :
    n * |cavityAmp n-1| ≤ 1 ∧ (n:ℝ) * |1-cavityAmp n^2| ≤ 1 := by
  have a : 0 ≤ cavityAmp n := Real.sqrt_nonneg _
  have b : cavityAmp n^2 ≤ 1 := by
    rw [cavity_amp_sq,div_le_one (by positivity)];linarith
  have c : cavityAmp n ≤ 1 := by nlinarith
  rw [abs_of_nonpos (sub_nonpos.mpr c),abs_of_nonneg (sub_nonneg.mpr b)]
  have u : (n:ℝ)*(1-cavityAmp n^2) ≤ 1 := by
    rw [cavity_amp_sq]
    field_simp
    linarith
  exact ⟨(mul_le_mul_of_nonneg_left (by nlinarith : -(cavityAmp n-1) ≤ 1-cavityAmp n^2)
    (Nat.cast_nonneg _)).trans u,u⟩

def cavityDelta (β : ℝ) (g : Sample n) (p : History n) :=
  (cavityAmp n-1)*Gaction β g p + (n:ℝ)*(1-cavityAmp n^2)*(β^2/4)*‖Qblock β p‖^2

def cavityCost (β : ℝ) := 3*β + β^2/4

theorem cavity_control {g : Sample n} (h : g ∉ energyOut n) (hb : 0 < β) (p : History n) :
    |cavityDelta β g p| ≤ cavityCost β := by
  unfold cavityDelta cavityCost
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (small_action h hb p) (abs_nonneg _)).trans ?_
    linarith [mul_le_mul_of_nonneg_right (cavity_bounds n).1 hb.le]
  have q : ‖Qblock β p‖ ≤ 1 := cross_unit β p p
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (by positivity : 0 ≤ β^2/4),abs_of_nonneg (sq_nonneg ‖Qblock β p‖)]
  exact (mul_le_of_le_one_right (by positivity) (by nlinarith [norm_nonneg (Qblock β p)])).trans
    (mul_le_of_le_one_left (by positivity) (cavity_bounds n).2)

theorem cavity_delta_meas (β : ℝ) (g : Sample n) : Measurable (cavityDelta β g) :=
  (measurable_const.mul (G_meas β g)).add (measurable_const.mul (quad_meas n β))

theorem cavity_weight (β : ℝ) (X : Kern) (g : Sample n) (p : History n) :
    pathWeight β 1 (-(β^2/4)) X g p * Real.exp (cavityDelta β g p) =
      pathWeight β (cavityAmp n) (-(cavityAmp n ^ 2*β^2/4)) X g p := by
  rw [pathWeight,pathWeight,← Real.exp_add,markTerm,markTerm,cavityDelta]
  congr 1
  ring

-- REPORTS
end SK
end
end
#check SK.cavity_amp_sq
#print axioms SK.cavity_amp_sq
#check SK.cavity_bounds
#print axioms SK.cavity_bounds
#check SK.cavity_control
#print axioms SK.cavity_control
#check SK.cavity_delta_meas
#print axioms SK.cavity_delta_meas
#check SK.cavity_weight
#print axioms SK.cavity_weight
