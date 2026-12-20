module
public import SKRDeletionGaussian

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

theorem normalization_lower (x K D : ℝ) (h : 0 < D) :
    Real.exp (-K)*(2+x-D/Real.exp K) ≤ Real.exp x/D := by
  have y := Real.log_le_sub_one_of_pos (div_pos h (Real.exp_pos K))
  rw [Real.log_div h.ne' (Real.exp_pos _).ne',Real.log_exp] at y
  refine (mul_le_mul_of_nonneg_left (show 2+x-D/Real.exp K ≤
    x-Real.log D+K+1 by linarith) (Real.exp_pos (-K)).le).trans ?_
  refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add,show -K+(x-Real.log D+K)=x-Real.log D by ring,
    Real.exp_sub,Real.exp_log h]

theorem normal_density {K : ℝ} (j : Integrable f μ) (e : (∫ x, f x ∂μ) = 0)
    (u : Integrable (fun x => Real.exp (f x)) μ) (b : (∫ x, Real.exp (f x) ∂μ) ≤ Real.exp K)
    (p : Integrable g μ) (a : (∫ x, g x ∂μ) ≤ Real.exp K) (r : ∀ x, 1 ≤ g x) :
    Integrable (fun x => Real.exp (f x)/g x) μ ∧
    (∫ x, Real.exp (f x)/g x ∂μ) ∈ Set.Icc (Real.exp (-K)) (Real.exp K) := by
  have h x : 0 < g x := zero_lt_one.trans_le (r x)
  have w x := div_le_self (Real.exp_pos (f x)).le (r x)
  have t := u.mono' (u.aemeasurable.div p.aemeasurable).aestronglyMeasurable
    (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le
      ((abs_of_pos (div_pos (Real.exp_pos _) (h x))).trans_le (w x)))
  refine ⟨t,?_,(integral_mono t u w).trans b⟩
  have s := (integrable_const (μ:=μ) (2:ℝ)).add j
  have y := p.div_const (Real.exp K)
  refine le_trans ?_ (integral_mono ((s.sub y).const_mul (Real.exp (-K))) t
    (fun x => normalization_lower _ _ _ (h x)))
  simp only [Pi.sub_apply,Pi.add_apply,integral_const_mul]
  rw [integral_sub (f:=fun x => 2+f x) s y,integral_add (integrable_const _) j,
    integral_const,probReal_univ,one_smul,e,integral_div]
  have l := (div_le_one (Real.exp_pos K)).mpr a
  exact le_mul_of_one_le_right (Real.exp_pos _).le (by linarith)

def rowDensity (Γ β : ℝ) (J : Sample n) (g : Fin n → ℝ) (z : Fin m → Duo n 1) :=
  Real.exp (many (rowAction β g) z) / rowZ Γ β J m g

theorem deleted_density (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n) (J : Sample n)
    (z : Fin m → Duo n 1) :
    Integrable (fun g => rowDensity Γ β J g z) (white (Fin n)) ∧
    (∫ g, rowDensity Γ β J g z ∂white (Fin n)) ∈
      Set.Icc (Real.exp (-rowBudget m β)) (Real.exp (rowBudget m β)) :=
  normal_density (joint_row_zero β z).1 (joint_row_zero β z).2 (weight_gaussian hn β z).1
    (weight_gaussian hn β z).2 (rowZ_cap hg hb hn J m).1 (rowZ_cap hg hb hn J m).2
    (fun g => restore_many_floor hg hb J g m)

-- REPORTS
end SK
end
end
#check SK.normalization_lower
#print axioms SK.normalization_lower
#check SK.normal_density
#print axioms SK.normal_density
#check SK.deleted_density
#print axioms SK.deleted_density
