module
public import SKBlockCriterion

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {m n : ℕ} {β Γ : ℝ}

def tensorSite (m n : ℕ) : Cube m × Cube n ≃ Cube (m+n) := Fin.appendEquiv m n

def Factors (L : Mat (Cube (m+n))) (A : Mat (Cube m)) (B : Mat (Cube n)) :=
  ∀ x y : Cube m × Cube n, L (tensorSite m n x) (tensorSite m n y) =
    A x.1 y.1 * B x.2 y.2

theorem factors_mul {L R : Mat (Cube (m+n))} {A C : Mat (Cube m)} {B D : Mat (Cube n)}
    (h : Factors L A B) (g : Factors R C D) : Factors (L*R) (A*C) (B*D) := by
  intro x y
  rw [Matrix.mul_apply,← Equiv.sum_comp (tensorSite m n),Fintype.sum_prod_type,
    Matrix.mul_apply,Matrix.mul_apply,Finset.sum_mul]
  refine sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [h,g];ring

theorem factors_trace {L : Mat (Cube (m+n))} {A : Mat (Cube m)} {B : Mat (Cube n)}
    (h : Factors L A B) : Matrix.trace L = Matrix.trace A * Matrix.trace B := by
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [← Equiv.sum_comp (tensorSite m n),Fintype.sum_prod_type,Finset.sum_mul]
  exact sum_congr rfl fun i _ => by rw [Finset.mul_sum];exact sum_congr rfl fun j _ => h (i,j) (i,j)

theorem factors_diag {d : Cube (m+n) → ℂ} {a : Cube m → ℂ} {b : Cube n → ℂ}
    (e : ∀ x, d (tensorSite m n x) = a x.1 * b x.2) :
    Factors (Matrix.diagonal d) (Matrix.diagonal a) (Matrix.diagonal b) := by
  rintro ⟨x,y⟩ ⟨z,w⟩
  by_cases l : x = z <;> by_cases r : y = w <;>
    simp [(tensorSite m n).injective.eq_iff,l,r,e]

theorem factors_step (m n : ℕ) (Γ β t : ℝ) :
    Factors (step (0 : Sample (m+n)) Γ β t)
      (step (0 : Sample m) Γ β t) (step (0 : Sample n) Γ β t) := by
  rintro ⟨x,y⟩ ⟨z,w⟩
  simp only [step,Matrix.of_apply,energy,Pi.zero_apply,zero_mul,sum_const_zero,mul_zero,
    Real.exp_zero,one_mul,free,Fin.prod_univ_add,Complex.ofReal_mul]
  change (↑(∏ i : Fin m, pair _ _ (Fin.append x y (Fin.castAdd n i))
    (Fin.append z w (Fin.castAdd n i))) : ℂ) * ↑(∏ i : Fin n, pair _ _
    (Fin.append x y (Fin.natAdd m i)) (Fin.append z w (Fin.natAdd m i))) = _
  simp only [Fin.append_left,Fin.append_right]

theorem factors_power {L : Mat (Cube (m+n))} {A : Mat (Cube m)} {B : Mat (Cube n)}
    (h : Factors L A B) (k : ℕ) : Factors (L^k) (A^k) (B^k) := by
  induction k with
  | zero =>
    simp only [pow_zero]
    exact factors_diag (d := fun _ => 1) (a := fun _ => 1) (b := fun _ => 1) (fun _ => (one_mul _).symm)
  | succ k ih => simp only [pow_succ];exact factors_mul ih h

theorem factors_arc (m n : ℕ) (Γ u v : ℝ) :
    Factors (propM (0 : Cube (m+n) → ℝ) Γ u v)
      (propM (0 : Cube m → ℝ) Γ u v) (propM (0 : Cube n → ℝ) Γ u v) := by
  intro x y
  have a (k) (i j : Cube k) :
      Tendsto (fun t => slices (0 : Sample k) Γ (v-u) t i j) atTop
        (𝓝 (propM 0 Γ u v i j)) := by
    have b := trotter (0 : Sample k) Γ (v-u)
    rw [H,show energy (0 : Sample k) = 0 by ext;simp [energy],← propM_energy] at b
    exact (continuous_apply_apply i j).continuousAt.tendsto.comp b
  exact tendsto_nhds_unique (a _ _ _) (((a m x.1 y.1).mul (a n x.2 y.2)).congr
    fun k => (factors_power (factors_step m n Γ (v-u) _) k x y).symm)

-- REPORTS
end SK
end
end
#check SK.factors_mul
#print axioms SK.factors_mul
#check SK.factors_trace
#print axioms SK.factors_trace
#check SK.factors_diag
#print axioms SK.factors_diag
#check SK.factors_step
#print axioms SK.factors_step
#check SK.factors_power
#print axioms SK.factors_power
#check SK.factors_arc
#print axioms SK.factors_arc
