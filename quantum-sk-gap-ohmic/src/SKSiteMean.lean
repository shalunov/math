module
public import SKLocalWords

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {S T : Finset (Fin n)}
open Matrix

def mean2 (f : Fin n → Fin n → ℂ) : ℂ := (n:ℂ)⁻¹ * ((n:ℂ)⁻¹ * ∑ i, ∑ j, f i j)

theorem mean_swap (f : Fin n → Fin n → ℂ) : mean2 (fun i j => f j i) = mean2 f := by
  unfold mean2;rw [sum_comm]

theorem mean_sub (f g : Fin n → Fin n → ℂ) :
    mean2 f - mean2 g = mean2 (fun i j => f i j - g i j) := by
  simp only [mean2,sum_sub_distrib,mul_sub]

theorem mean_add (f g : Fin n → Fin n → ℂ) :
    mean2 f + mean2 g = mean2 (fun i j => f i j + g i j) := by
  simp only [mean2,sum_add_distrib,mul_add]

theorem mean_mul (c : ℂ) (f : Fin n → Fin n → ℂ) :
    mean2 (fun i j => c * f i j) = c * mean2 f := by
  simp only [mean2,← mul_sum];ring

theorem mean_integral (f : Fin n → Fin n → Bonds n → ℂ)
    (hi : ∀ i j, Integrable (f i j) (bondLaw n)) :
    Integrable (fun J => mean2 (fun i j => f i j J)) (bondLaw n) ∧
    (∫ J, mean2 (fun i j => f i j J) ∂bondLaw n) =
      mean2 (fun i j => ∫ J, f i j J ∂bondLaw n) := by
  have v (i : Fin n) := integrable_finsetSum Finset.univ (fun j _ => hi i j)
  unfold mean2
  refine ⟨((integrable_finsetSum Finset.univ (fun i _ => v i)).const_mul _).const_mul _,?_⟩
  rw [integral_const_mul,integral_const_mul,integral_finsetSum _ (fun i _ => v i)]
  simp_rw [integral_finsetSum _ (fun j _ => hi _ j)]

theorem mean_control (hn : 0 < n) (f : Fin n → Fin n → ℂ) {A B : ℝ}
    (h : ∀ i j, ‖f i j‖ ≤ A + if i = j then B else 0) :
    ‖mean2 f‖ ≤ A + B / n := by
  have u (i : Fin n) : ‖∑ j, f i j‖ ≤ n*A + B := by
    refine (norm_sum_le _ _).trans ((sum_le_sum (s := univ) (fun j _ => h i j)).trans_eq ?_)
    simp [sum_add_distrib]
  rw [mean2,norm_mul,norm_mul,norm_inv,Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((norm_sum_le _ _).trans (sum_le_sum (s := univ) (fun i _ => u i)))
    (by positivity)) (by positivity)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

theorem mean_uniform (hn : 0 < n) (f : Fin n → Fin n → ℂ) {A : ℝ}
    (h : ∀ i j, ‖f i j‖ ≤ A) : ‖mean2 f‖ ≤ A := by
  simpa using mean_control hn f (A := A) (B := 0) (by simpa)

variable {Γ β : ℝ} {k l : ℕ}
def prodAvg (Γ β : ℝ) (a : LocalWord n k) (b : LocalWord n l) :=
  averaged Γ β (fun J => a.avg Γ J * b.avg Γ J)

def pairE (Γ β : ℝ) (a : LocalWord n k) (b : LocalWord n l) (i j : Fin n) :=
  averaged Γ β (fun J => a.mat Γ J i * b.mat Γ J j)

theorem pair_assembly (hg : 0 ≤ Γ) (hb : 0 ≤ β) (a : LocalWord n k) (b : LocalWord n l) :
    Integrable (expectation Γ β (fun J => a.avg Γ J * b.avg Γ J)) (bondLaw n) ∧
    prodAvg Γ β a b = mean2 (pairE Γ β a b) := by
  have hi (i j : Fin n) := (microscopic_word hg hb (atPair a b i j)).1
  simp_rw [pair_eval] at hi
  have q := mean_integral (fun i j => expectation Γ β (fun J => a.mat Γ J i * b.mat Γ J j)) hi
  have e : expectation Γ β (fun J => a.avg Γ J * b.avg Γ J) =
      fun J => mean2 (fun i j => expectation Γ β
        (fun P => a.mat Γ P i * b.mat Γ P j) J) := by
    funext J
    simp only [expectation,LocalWord.avg,Matrix.smul_mul,Matrix.mul_smul,Finset.sum_mul,
      Finset.mul_sum,trace_smul,smul_eq_mul,trace_sum,mean2]
    rw [sum_comm]
  unfold prodAvg averaged
  rw [e]
  exact q

-- REPORTS
end SK
end
end
#check SK.mean_swap
#print axioms SK.mean_swap
#check SK.mean_sub
#print axioms SK.mean_sub
#check SK.mean_add
#print axioms SK.mean_add
#check SK.mean_mul
#print axioms SK.mean_mul
#check SK.mean_integral
#print axioms SK.mean_integral
#check SK.mean_control
#print axioms SK.mean_control
#check SK.mean_uniform
#print axioms SK.mean_uniform
#check SK.pair_assembly
#print axioms SK.pair_assembly
