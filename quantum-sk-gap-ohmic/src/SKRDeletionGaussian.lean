module
public import SKRDataLimit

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

variable {F : (Fin m → Rail (n+1)) → ℝ}

variable {z : Fin m → Duo n 1}

def rowBudget (m : ℕ) (β : ℝ) := ((m:ℝ)^2 * β^2) / 2

def rowZ (Γ β : ℝ) (J : Sample n) (m : ℕ) (g : Fin n → ℝ) :=
  expoZ (bathSample Γ β J m) (many (rowAction β g))

theorem weight_gaussian (hn : 0 < n) (β : ℝ) (z : Fin m → Duo n 1) :
    Integrable (fun g => Real.exp (many (rowAction β g) z)) (white (Fin n)) ∧
      (∫ g, Real.exp (many (rowAction β g) z) ∂white (Fin n)) ≤ Real.exp (rowBudget m β) := by
  have q := row_laplace β z 1
  simp only [one_mul,one_pow] at q
  refine ⟨?_,q.trans_le (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
    (full_load_bound hn β z) (by norm_num)))⟩
  by_contra h
  exact (Real.exp_pos _).ne' (q.symm.trans (integral_undef h))

theorem joint_row_zero (β : ℝ) (z : Fin m → Duo n 1) :
    Integrable (fun g => many (rowAction β g) z) (white (Fin n)) ∧
      (∫ g, many (rowAction β g) z ∂white (Fin n)) = 0 := by
  have e (i : Fin m) (j : Fin n) := (white_int j).mul_const (rowLoad β j (z i))
  have f (i : Fin m) : Integrable (fun g => rowAction β g (z i)) (white (Fin n)) :=
    integrable_finsetSum _ (fun j _ => e i j)
  refine ⟨integrable_finsetSum _ (fun i _ => f i),?_⟩
  simp only [many]
  rw [integral_finsetSum _ (fun i _ => f i)]
  exact sum_eq_zero fun i _ => by
    simp only [rowAction]
    rw [integral_finsetSum _ (fun j _ => e i j)]
    simp only [integral_mul_const,white_mean,zero_mul,sum_const_zero]

theorem rowZ_meas (Γ β : ℝ) (J : Sample n) (m : ℕ) [IsProbabilityMeasure (unweightedPair Γ β J)] :
    Measurable (rowZ Γ β J m) :=
  (joint_row_action β n m).exp.stronglyMeasurable.integral_prod_right' (ν:=bathSample Γ β J m)
    |>.measurable

theorem rowZ_cap (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n) (J : Sample n) (m : ℕ) :
    Integrable (rowZ Γ β J m) (white (Fin n)) ∧
    (∫ g, rowZ Γ β J m g ∂white (Fin n)) ≤ Real.exp (rowBudget m β) := by
  have := pair_before_prob hg hb J
  have f : Tame (fun z : Fin m → Duo n 1 => (∑ i, fullLoad β z i ^ 2)/2) := by
    simp only [div_eq_mul_inv]
    exact tame_mul (tame_sum (F:=fun i z => fullLoad β z i ^ 2)
      (fun i => tame_sq (many_tame m (row_tame β i)))) (tame_const _)
  have e := exp_swap (μ:=bathSample Γ β J m) (f:=fun g => many (rowAction β g))
    (joint_row_action β n m) f (fun z => by simpa only [one_mul,one_pow] using row_laplace β z 1)
  refine ⟨e.1,e.2.trans_le ?_⟩
  exact (integral_mono (μ:=bathSample Γ β J m) (tame_int (tame_exp f))
    (integrable_const (Real.exp (rowBudget m β))) (fun z => Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (full_load_bound hn β z) (by norm_num)))).trans_eq (by simp)

-- REPORTS
end SK
end
end
#check SK.weight_gaussian
#print axioms SK.weight_gaussian
#check SK.joint_row_zero
#print axioms SK.joint_row_zero
#check SK.rowZ_meas
#print axioms SK.rowZ_meas
#check SK.rowZ_cap
#print axioms SK.rowZ_cap
