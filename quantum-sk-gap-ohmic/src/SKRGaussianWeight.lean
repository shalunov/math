module
public import SKRFloor

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1100000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

variable {l : ℕ} {J : Sample n}

theorem row_laplace (β : ℝ) (z : Fin m → Duo n 1) (a : ℝ) :
    (∫ g, Real.exp (a * many (rowAction β g) z) ∂white (Fin n)) =
     Real.exp (a^2 * (∑ i, fullLoad β z i ^ 2) / 2) := by
  have h (g : Fin n → ℝ) : a * many (rowAction β g) z =
      (∑ i, a * fullLoad β z i * g i) + 0 := by
    simp only [many,rowAction,fullLoad,Finset.mul_sum,Finset.sum_mul,add_zero]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  simp_rw [h,white_laplace]
  simp only [mul_pow,Finset.mul_sum,add_zero]

theorem joint_row_action (β : ℝ) (n m : ℕ) :
    Measurable (fun p : (Fin n → ℝ) × (Fin m → Duo n 1) => many (rowAction β p.1) p.2) :=
  Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
    ((measurable_pi_apply j).comp measurable_fst).mul
      ((row_tame β j).1.comp ((measurable_pi_apply i).comp measurable_snd))

def manyEnergy (β : ℝ) (z : Fin m → Duo n 1) := (2:ℝ)^2 * (∑ i, fullLoad β z i ^ 2) / 2

theorem energy_tame (β : ℝ) (n m : ℕ) : Tame (manyEnergy (n:=n) (m:=m) β) := by
  unfold manyEnergy
  simp only [div_eq_mul_inv]
  exact tame_mul (tame_mul (tame_const _) (tame_sum (F:=fun i z => fullLoad β z i ^ 2)
    (fun i => tame_sq (many_tame m (row_tame β i))))) (tame_const _)

def rowSecond (Γ β : ℝ) (J : Sample n) (m : ℕ) (g : Fin n → ℝ) :=
  ∫ z, Real.exp (many (rowAction β g) z) ^ 2 ∂bathSample Γ β J m

theorem row_second_bound (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n) (J : Sample n) (m : ℕ) :
    Integrable (rowSecond Γ β J m) (white (Fin n)) ∧
      (∫ g, rowSecond Γ β J m g ∂white (Fin n)) ≤ Real.exp (2*(m:ℝ)^2*β^2) := by
  have := pair_before_prob hg hb J
  have e := exp_swap (μ:=bathSample Γ β J m)
    (f:=fun g z => 2 * many (rowAction β g) z)
    ((joint_row_action β n m).const_mul 2) (energy_tame β n m)
    (fun z => row_laplace β z 2)
  have q : rowSecond Γ β J m = fun g =>
      expoZ (bathSample Γ β J m) (fun z => 2 * many (rowAction β g) z) := by
    funext g
    simp [rowSecond,expoZ,two_mul,Real.exp_add,sq]
  rw [q]
  refine ⟨e.1,e.2.trans_le ?_⟩
  refine (integral_mono (μ:=bathSample Γ β J m) (tame_int (tame_exp (energy_tame β n m)))
    (integrable_const (Real.exp (2*(m:ℝ)^2*β^2))) (fun z => Real.exp_le_exp.mpr ?_)).trans_eq (by simp)
  unfold manyEnergy
  linarith [full_load_bound hn β z]

-- REPORTS
end SK
end
end
#check SK.row_laplace
#print axioms SK.row_laplace
#check SK.joint_row_action
#print axioms SK.joint_row_action
#check SK.energy_tame
#print axioms SK.energy_tame
#check SK.row_second_bound
#print axioms SK.row_second_bound
