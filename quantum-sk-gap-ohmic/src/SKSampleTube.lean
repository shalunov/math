module
public import SKHeat

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator
namespace SK

variable {n : ℕ}
open Matrix Complex ProbabilityTheory
abbrev Bonds (n : ℕ) := Pair n → ℝ
def bondLaw (n : ℕ) : Measure (Bonds n) := Measure.pi (fun _ => gaussianReal 0 1)
instance bondProb (n : ℕ) : IsProbabilityMeasure (bondLaw n) := by unfold bondLaw;infer_instance

theorem original_law (n : ℕ) :
    (disorder n).map (fun g => fun p => coupling p g) = bondLaw n := iid_bonds _

theorem ham_cont (Γ : ℝ) : Continuous (fun J : Bonds n => ham (potential J) Γ) := by
  unfold ham
  refine Continuous.sub ?_ continuous_const
  apply continuous_matrix
  intro i j
  simp only [D,diagonal_apply]
  split
  · unfold potential; fun_prop
  · exact continuous_const

theorem energy_cont (Γ : ℝ) (z : ℂ) :
    Continuous (fun J : Bonds n => energyExp (ham (potential J) Γ) z) :=
  NormedSpace.exp_continuous.comp (continuous_const (y := z) |>.smul (ham_cont Γ))

theorem four_cont (Γ β : ℝ) (i j l r : Fin n) (u v w : ℝ) (z : ℂ) :
    Continuous (fun J : Bonds n => four (potential J) Γ β i j l r u v w z) := by
  unfold four
  simp_rw [← Z_trace]
  apply Continuous.div
  · apply Continuous.matrix_trace
    repeat' first | exact energy_cont _ _ | exact continuous_const | apply Continuous.mul
  · exact (energy_cont _ _).matrix_trace
  · intro J
    rw [Z_trace (basis (potential J) Γ)]
    exact Complex.ofReal_ne_zero.mpr (partition_pos _ _).ne'

theorem four_entire (d : Cube n → ℝ) (Γ β : ℝ) (i j l r : Fin n) (u v w : ℝ) :
    Differentiable ℂ (four d Γ β i j l r u v w) := by
  have expD : Differentiable ℂ (energyExp (ham d Γ)) :=
    differentiable_exp_smul_const ℂ _
  have tr := (LinearMap.toContinuousLinearMap
    (Matrix.traceLinearMap (Cube n) ℂ ℂ)).differentiable
  unfold four
  apply Differentiable.div_const
  refine tr.comp ?_
  have comp (f : ℂ → ℂ) (h : Differentiable ℂ f) :
      Differentiable ℂ (fun z => energyExp (ham d Γ) (f z)) := expD.comp h
  repeat' first | apply Differentiable.mul | exact differentiable_const _ | (apply comp; fun_prop)

theorem FD (d : Cube n → ℝ) (Γ β h a : ℝ) :
    Differentiable ℂ (thermalF d Γ β h a) := by
  unfold thermalF
  apply Differentiable.div_const
  apply Differentiable.fun_sum
  intro i _
  apply Differentiable.fun_sum
  intro j _
  unfold placed
  by_cases hh : h < a
  · simp only [if_pos hh];apply four_entire 
  · simp only [if_neg hh];apply four_entire

theorem FC (n : ℕ) (Γ β h a : ℝ) (z : ℂ) :
    Continuous (fun J : Bonds n => thermalF (potential J) Γ β h a z) := by
  unfold thermalF
  apply Continuous.div_const
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  unfold placed
  split <;> exact four_cont ..

theorem bound_F (hn : 0 < n) (d : Cube n → ℝ) (Γ : ℝ) {β h a : ℝ}
    (hh : 0 ≤ h) (ha : 0 ≤ a) {z : ℂ} (hz : 0 ≤ z.im) (hs : z.im*(h+a) ≤ β) :
    ‖thermalF d Γ β h a z‖ ≤ 1 := by
  rw [thermalF,norm_div,norm_pow,Complex.norm_natCast]
  apply (div_le_one (by positivity : 0 < (n:ℝ)^2)).mpr
  have hb : (∑ _i : Fin n, ∑ _j : Fin n, (1:ℝ)) = (n:ℝ)^2 := by simp [sq]
  refine (norm_sum_le _ _).trans (le_trans ?_ hb.le)
  exact sum_le_sum fun i _ => (norm_sum_le _ _).trans
    (sum_le_sum fun j _ => placement_strip d Γ i j hh ha hz hs)

theorem bound_D (hn : 0 < n) (d : Cube n → ℝ) (Γ : ℝ) {β h a : ℝ}
    (hh : 0 ≤ h) (ha : 0 ≤ a) {z : ℂ} (hz : 0 ≤ z.im) (hs : z.im*(h+a) ≤ β) :
    ‖thermalD d Γ β h a z‖ ≤ 1 := by
  have h0 := bound_F hn d Γ (le_refl 0) ha hz
    ((mul_le_mul_of_nonneg_left (add_le_add_left hh a) hz).trans hs)
  have h1 := bound_F hn d Γ hh ha hz hs
  rw [thermalD,norm_div]
  norm_num
  linarith [norm_sub_le (thermalF d Γ β h a z) (thermalF d Γ β 0 a z)]

-- REPORTS
end SK
end
end
#check SK.original_law
#print axioms SK.original_law
#check SK.ham_cont
#print axioms SK.ham_cont
#check SK.energy_cont
#print axioms SK.energy_cont
#check SK.four_cont
#print axioms SK.four_cont
#check SK.four_entire
#print axioms SK.four_entire
#check SK.FD
#print axioms SK.FD
#check SK.FC
#print axioms SK.FC
#check SK.bound_F
#print axioms SK.bound_F
#check SK.bound_D
#print axioms SK.bound_D
