module
public import SKStaticL2
public import Mathlib.Algebra.Group.Pointwise.Set.Finite

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ : ℝ}
open Matrix
open scoped Pointwise
variable {S : Set (SpinMat n)} {k l r : ℕ} {b : ℝ}

def realTr (A : SpinMat n) := (trace A).re

theorem real_star_trace (A : SpinMat n) : realTr (star A) = realTr A := by
  simp [realTr,Matrix.star_eq_conjTranspose,trace_conjTranspose]

theorem reflect_cs (A B : SpinMat n) :
    2 * realTr (A*B) ≤ realTr (star A*A) + realTr (B*star B) := by
  have h : 0 ≤ realTr ((star A-B)*star (star A-B)) := by
    rw [realTr,trace_square,Complex.ofReal_re]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have c := real_star_trace (B*A)
  rw [star_mul,realTr,realTr,trace_mul_comm B] at c
  rw [realTr,star_sub,star_star,sub_mul,mul_sub,mul_sub,trace_sub,trace_sub,trace_sub,
    Complex.sub_re,Complex.sub_re,Complex.sub_re,trace_mul_comm B A] at h
  unfold realTr
  linarith

theorem words_finite (s : S.Finite) (l : ℕ) : (S^l).Finite := by
  induction l with
  | zero => rw [pow_zero];exact Set.finite_singleton 1
  | succ l ih => rw [pow_succ];exact ih.mul s

theorem words_join {A B : SpinMat n} (a : A ∈ S^k) (d : B ∈ S^l) :
    A*B ∈ S^(k+l) := by
  rw [pow_add];exact Set.mem_mul.mpr ⟨A,a,B,d,rfl⟩

theorem words_split {A : SpinMat n} (a : A ∈ S^(k+l)) :
    ∃ X ∈ S^k, ∃ Y ∈ S^l, X*Y=A := by
  rw [pow_add] at a;exact Set.mem_mul.mp a

theorem words_const {A : SpinMat n} (a : A ∈ S) (k : ℕ) : A^k ∈ S^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ A];exact words_join ih (show A ∈ S^1 by simpa using a)

theorem words_star (s : ∀ X ∈ S, star X ∈ S) {A : SpinMat n} (a : A ∈ S^k) :
    star A ∈ S^k := by
  induction k generalizing A with
  | zero => simp only [pow_zero,Set.mem_one] at *;simp [a]
  | succ k ih =>
    obtain ⟨X,x,Y,y,rfl⟩ := words_split a
    rw [star_mul,Nat.add_comm]
    exact words_join (show star Y ∈ S^1 by simpa using s Y (by simpa using y)) (ih x)

theorem peak_half (s : ∀ X ∈ S, star X ∈ S) (cap : ∀ X ∈ S^(k+k), realTr X ≤ b)
    {A B : SpinMat n} (a : A ∈ S^k) (c : B ∈ S^k) (e : realTr (A*B) = b) :
    realTr (star A*A) = b := by
  have p := cap _ (words_join c (words_star s c))
  have q := cap _ (words_join (words_star s a) a)
  linarith [reflect_cs A B]

theorem peak_double (s : ∀ X ∈ S, star X ∈ S) (cap : ∀ X ∈ S^(k+k), realTr X ≤ b)
    {A R : SpinMat n} (a : A ∈ S^l) (c : R ∈ S^r) (e : realTr (A*R) = b)
    (h : l ≤ k) (g : l+r=k+k) :
    ∃ T ∈ S^((k-l)+(k-l)), realTr (star A*A*T) = b := by
  rw [show r=(k-l)+k by omega] at c
  obtain ⟨X,x,Y,y,rfl⟩ := words_split c
  have ax := words_join a x
  rw [show l+(k-l)=k by omega] at ax
  rw [← mul_assoc] at e
  refine ⟨X * star X,words_join x (words_star s x),?_⟩
  have v := peak_half s cap ax y e
  rw [realTr,star_mul,mul_assoc,trace_mul_comm] at v
  simp only [realTr,mul_assoc] at v ⊢
  exact v

-- REPORTS
end SK
end
end
#check SK.real_star_trace
#print axioms SK.real_star_trace
#check SK.reflect_cs
#print axioms SK.reflect_cs
#check SK.words_finite
#print axioms SK.words_finite
#check SK.words_join
#print axioms SK.words_join
#check SK.words_split
#print axioms SK.words_split
#check SK.words_const
#print axioms SK.words_const
#check SK.words_star
#print axioms SK.words_star
#check SK.peak_half
#print axioms SK.peak_half
#check SK.peak_double
#print axioms SK.peak_double
