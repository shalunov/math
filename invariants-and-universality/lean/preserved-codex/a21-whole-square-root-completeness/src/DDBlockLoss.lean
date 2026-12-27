import DDTriple
noncomputable section
open Function Filter Topology MeasureTheory Set
open scoped ENNReal
namespace ToralAbC.Nested.Descent.Shift.Paired
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel DualGauge Decoration
open scoped Classical


theorem block_loss (P : ℤ → Prop) (u : ℤ) {q l : ℕ} {d : ℝ} (hl : 3 ≤ l)
    (hd : 0 ≤ d) (h : ∀ i : Fin (l-3), loss P (u+q+i.val*(q:ℤ)) q ≤ q*d) :
    loss P u (l*q) ≤ l*(q:ℝ)*d+3*q := by
  have hh := loss_bound P (u+q) _ h
  have h₁ := loss_le P u q
  have h₂ := loss_le P (u+↑(q+(l-3)*q)) (2*q)
  have he : l*q = q+(l-3)*q+2*q := by
    conv => lhs; rw [show l=1+(l-3)+2 by omega]
    ring
  rw [he,loss_add,loss_add]
  push_cast at h₂ ⊢
  have hm := mul_le_mul_of_nonneg_right
    (show ((l-3:ℕ):ℝ) ≤ l by exact_mod_cast Nat.sub_le l 3)
    (show 0 ≤ (q:ℝ)*d by positivity)
  linarith

def protectedAt (u : ℤ) (q M L : ℕ) (P : ℤ → Prop) (p : ℤ) :=
  P p ∧ sheltered (u-p) q M L

theorem covered_loss (P : ℤ → Prop) (u : ℤ) (q M L : ℕ) :
    loss P u (M*q) ≤ loss (protectedAt u q M L P) u (M*q) + 2*((L:ℝ)+2)*q := by
  have h := loss_guard P u (M*q) (Q:=protectedAt u q M L P) ((L+2)*q)
  push_cast at h
  rw [mul_assoc]
  apply h
  intro p hl hr hp
  exact ⟨hp,by unfold sheltered; constructor <;> omega⟩

theorem cell_budget {N q l L n : ℕ} {d : ℝ}
    (hg : 2^n*L ≤ N*l) (hl : 2^n ≤ l) (hN : 0 < N) :
    N*((l:ℝ)*q*d+3*q)+2*((L:ℝ)+2)*q+q ≤
      (N:ℝ)*l*q*(d + (allowance n-allowance (n+1))) := by
  have h₁ : (2:ℝ)^n*L ≤ (N:ℝ)*l := by exact_mod_cast hg
  have h₂ : (2:ℝ)^n ≤ l := by exact_mod_cast hl
  have h₃ : (1:ℝ) ≤ N := by exact_mod_cast hN
  have h₄ : (2:ℝ)^n ≤ (N:ℝ)*l :=
    h₂.trans (le_mul_of_one_le_left (by positivity) h₃)
  have h₅ := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) N)
  have h₆ : (2:ℝ)^n * (allowance n - allowance (n+1)) = 16 := by
    unfold allowance
    rw [pow_succ,one_div,inv_pow]
    field_simp
    ring
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^n by positivity)
  linarith [congrArg (fun x : ℝ => (N:ℝ)*l*q*x) h₆,
    mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℝ) q),
    mul_le_mul_of_nonneg_right h₄ (Nat.cast_nonneg (α:=ℝ) q),
    mul_le_mul_of_nonneg_right h₅ (Nat.cast_nonneg (α:=ℝ) q),
    show 0 ≤ (N:ℝ)*l*q by positivity]


end ToralAbC.Nested.Descent.Shift.Paired
