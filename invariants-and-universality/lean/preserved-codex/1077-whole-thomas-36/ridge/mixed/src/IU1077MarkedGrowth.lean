import IU1077MarkGate
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Spin.Marking
noncomputable section
open Function Subgroup Set

variable {G : Type} [Group G] {W : Alphabet G} {δ m : ℕ} {t : G} (A : Marking W δ m t)

theorem segment {i j : ℤ} (h : i < j) :
    A.D + 2*W.d (A.f (i+1)) (A.f j) ≤ 2*W.d (A.f i) (A.f j) := by
  have r := A.forward (x := A.f i) (y := A.f j) (i := i)
    (by rw [A.P.zero]; omega) (A.P.mark_ahead A.seq.line h).1
  have l : A.D < A.P.d (A.f i) (A.f i) (A.f (i+1)) := A.seq.low i
  have b := A.bound (A.f i) (A.f i) (A.f (i+1))
  have := A.units
  omega

theorem drift (i : ℤ) (n : ℕ) : A.D*n ≤ 2*W.d (A.f i) (A.f (i+n)) := by
  induction n generalizing i with
  | zero => rw [Nat.mul_zero]; omega
  | succ n ih =>
    have l := ih (i+1)
    rw [Nat.mul_succ,Int.natCast_succ,show i+((n:ℤ)+1) = i+1+n by omega]
    have := A.segment (show i < i+1+n by omega)
    omega

theorem across (i : ℤ) (n : ℕ) : W.d (A.f i) (A.f (i+n)) ≤ 2*A.D*n := by
  induction n with
  | zero => simp only [Int.natCast_zero,add_zero,W.d_zero.mpr rfl,Nat.mul_zero,le_refl]
  | succ n ih =>
    rw [Nat.mul_succ,Int.natCast_succ,← add_assoc]
    exact (W.d_triangle ..).trans (Nat.add_le_add ih (A.seq.length _))

theorem few_steps {i j : ℤ} (a : i ≤ j+3) (b : j ≤ i+3) : W.d (A.f i) (A.f j) ≤ 6*A.D := by
  rcases le_total i j with k|k
  · have l := A.across i (j-i).toNat
    rw [show i+↑(j-i).toNat = j by omega] at l
    exact l.trans ((Nat.mul_le_mul_left _ (show (j-i).toNat ≤ 3 by omega)).trans (by omega))
  rw [W.d_symm]
  have l := A.across j (i-j).toNat
  rw [show j+↑(i-j).toNat = i by omega] at l
  exact l.trans ((Nat.mul_le_mul_left _ (show (i-j).toNat ≤ 3 by omega)).trans (by omega))

end
end IU1077.Spin.Marking
