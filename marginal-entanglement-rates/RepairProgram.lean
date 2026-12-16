module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section


/-! Kraus channels that act on each product basis state by a recorded
partial injection. They need not measure, or dephase, the input in that
basis. Their action on diagonal statistics is nevertheless classical. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Marginal

variable {X : Type} [Fintype X] [DecidableEq X]

structure Program (X : Type) where
  Branch : Type
  [finite : Fintype Branch]
  move : Branch → X → X
  amp : Branch → X → ℝ
  unit : ∀ x, ∑ b, amp b x ^ 2 = 1
  inj : ∀ b x y, amp b x ≠ 0 → amp b y ≠ 0 → move b x = move b y → x=y

attribute [instance] Program.finite
namespace Program

def idle (X : Type) : Program X where
  Branch := Unit
  move _ := id
  amp _ _ := 1
  unit _ := by simp
  inj _ _ _ _ _ h := h

def thenDo (P Q : Program X) : Program X where
  Branch := P.Branch × Q.Branch
  move b x := Q.move b.2 (P.move b.1 x)
  amp b x := P.amp b.1 x * Q.amp b.2 (P.move b.1 x)
  unit x := by
    rw [Fintype.sum_prod_type]
    simp_rw [mul_pow,← mul_sum,Q.unit,mul_one,P.unit]
  inj b x y hx hy he :=
    P.inj _ _ _ (left_ne_zero_of_mul hx) (left_ne_zero_of_mul hy)
      (Q.inj _ _ _ (right_ne_zero_of_mul hx) (right_ne_zero_of_mul hy) he)

def K (P : Program X) (b : P.Branch) : Matrix X X ℂ :=
  Matrix.of fun y x => if P.move b x=y then (P.amp b x : ℂ) else 0

lemma K_then (P Q : Program X) (b : P.Branch) (c : Q.Branch) :
    (P.thenDo Q).K (b,c) = Q.K c * P.K b := by
  ext y x
  simp only [K,thenDo,Matrix.of_apply,mul_apply,mul_ite,mul_zero]
  rw [sum_ite_eq]
  simp [mul_comm]

lemma K_idle : (idle X).K () = 1 := by
  ext y x
  simp [idle,K,Matrix.one_apply,eq_comm]

lemma disjoint (P : Program X) (b : P.Branch) (z : X) {x y : X} (h : x ≠ y) :
    P.K b z x = 0 ∨ P.K b z y = 0 := by
  by_cases h₁ : P.move b x = z
  · by_cases h₂ : P.move b y = z
    · by_cases hx : P.amp b x = 0
      · left; simp [K,hx]
      · have hy : P.amp b y = 0 := by
          by_contra hy
          exact h (P.inj b x y hx hy (h₁.trans h₂.symm))
        right; simp [K,hy]
    · right; simp [K,h₂]
  · left; simp [K,h₁]

lemma complete (P : Program X) : (∑ b, (P.K b)ᴴ * P.K b) = 1 := by
  ext x y
  rw [Matrix.sum_apply,Matrix.one_apply]
  by_cases he : x=y
  · subst y
    simp only [mul_apply,conjTranspose_apply,K,Matrix.of_apply,
      apply_ite (star : ℂ → ℂ),star_zero,ite_mul,zero_mul,mul_ite,mul_zero,
      Finset.sum_ite_eq,mem_univ,ite_true,Complex.star_def,Complex.conj_ofReal]
    exact_mod_cast (show ∑ b, P.amp b x * P.amp b x = 1 by
      simp only [← sq,P.unit])
  rw [if_neg he]
  apply sum_eq_zero; intro b _
  rw [Matrix.mul_apply]
  apply sum_eq_zero; intro z _
  rw [Matrix.conjTranspose_apply]
  rcases P.disjoint b z he with h|h <;> simp [h]

def run (P : Program X) (ρ : Matrix X X ℂ) := ∑ b, P.K b * ρ * (P.K b)ᴴ

lemma run_then (P Q : Program X) (ρ : Matrix X X ℂ) :
    (P.thenDo Q).run ρ = Q.run (P.run ρ) := by
  change (∑ b : P.Branch × Q.Branch, (P.thenDo Q).K b * ρ * ((P.thenDo Q).K b)ᴴ) = _
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [K_then,run,Matrix.mul_sum,Matrix.sum_mul,conjTranspose_mul,
    Matrix.mul_assoc]

lemma run_positive (P : Program X) {ρ : Matrix X X ℂ} (h : ρ.PosSemidef) :
    (P.run ρ).PosSemidef := by
  rw [← Matrix.nonneg_iff_posSemidef]
  exact sum_nonneg fun b _ => Matrix.nonneg_iff_posSemidef.mpr
    (h.mul_mul_conjTranspose_same _)

lemma run_trace (P : Program X) (ρ : Matrix X X ℂ) :
    Matrix.trace (P.run ρ) = Matrix.trace ρ := by
  rw [run,trace_sum]
  calc
    _ = ∑ b, Matrix.trace (((P.K b)ᴴ * P.K b) * ρ) := by
      apply sum_congr rfl; intro b _
      rw [trace_mul_comm,← Matrix.mul_assoc]
    _ = _ := by rw [← trace_sum,← Matrix.sum_mul,P.complete,Matrix.one_mul]

def pull (P : Program X) (L : X → ℝ) (x : X) :=
  ∑ b, P.amp b x ^ 2 * L (P.move b x)

lemma pull_then (P Q : Program X) (L : X → ℝ) (x : X) :
    (P.thenDo Q).pull L x = P.pull (Q.pull L) x := by
  change (∑ b : P.Branch × Q.Branch, (P.amp b.1 x * Q.amp b.2 (P.move b.1 x))^2 *
      L (Q.move b.2 (P.move b.1 x))) = _
  rw [Fintype.sum_prod_type]
  simp only [pull,mul_pow,mul_assoc,mul_sum]

lemma pull_le (P : Program X) {L : X → ℝ} {x : X} {c : ℝ}
    (h : ∀ b, P.amp b x ≠ 0 → L (P.move b x) ≤ c) :
    P.pull L x ≤ c := by
  calc
    _ ≤ ∑ b, P.amp b x ^ 2 * c := by
      apply sum_le_sum; intro b _
      by_cases hb : P.amp b x = 0
      · simp [hb]
      exact mul_le_mul_of_nonneg_left (h b hb) (sq_nonneg _)
    _ = c := by rw [← sum_mul,P.unit,one_mul]

lemma diagonal (P : Program X) (ρ : Matrix X X ℂ) (z : X) :
    ((P.run ρ) z z).re =
    ∑ b, ∑ x, if P.move b x=z then P.amp b x^2 * (ρ x x).re else 0 := by
  rw [run,Matrix.sum_apply,Complex.re_sum]
  apply sum_congr rfl; intro b _
  rw [Matrix.mul_apply,Complex.re_sum]
  apply sum_congr rfl; intro x _
  rw [Matrix.mul_apply,Matrix.conjTranspose_apply,sum_mul]
  rw [Finset.sum_eq_single x]
  · by_cases h : P.move b x = z <;> simp [K,h,Complex.mul_re] <;> ring
  · intro y _ hy
    rcases P.disjoint b z hy with h|h <;> simp [h]
  · simp

def readout (ρ : Matrix X X ℂ) (L : X → ℝ) := ∑ x, (ρ x x).re * L x

lemma readout_run (P : Program X) (ρ : Matrix X X ℂ) (L : X → ℝ) :
    readout (P.run ρ) L = readout ρ (P.pull L) := by
  simp only [readout,P.diagonal,pull,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm,sum_comm (s:=univ) (t:=univ) (f:=fun x b =>
     (ρ x x).re * (P.amp b x ^ 2 * L (P.move b x)))]
  apply sum_congr rfl; intro b _
  rw [sum_comm]
  apply sum_congr rfl; intro x _
  simp only [ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
  ring

#print axioms complete
#print axioms readout_run
end Program
end Marginal
end
