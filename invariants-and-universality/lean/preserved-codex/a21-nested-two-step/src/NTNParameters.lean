import NTNScale
import NTNOriginal

/-! Uniform sizes of the first two positive transitions. The unused third
digit in the sibling case refines individual words only. -/
noncomputable section
open Equiv Function
namespace ToralAbC.Nested
open Symbolic

structure Plan where
  V : ℕ
  K : ℕ
  Vbig : 8 ≤ V
  Kpos : 0 < K
  Keven : Even K
  div₀ : 2^12 ∣ (2*V)^2
  div₁ : (2*V)^2 ∣ (2*K)^3
  U₀ : Pos
  U₁ : Pos
  p₀ : ℕ
  p₁ : ℕ
  hp₀ : 2 ≤ p₀
  hp₁ : 2 ≤ p₁
  R₂ : ℕ
  R₃ : ℕ

namespace Plan
open Scale

def half (n : ℕ) := 2^(4*E n - 1)
theorem half_big (n : ℕ) : 8 ≤ half n :=
  le_trans (by decide : 8 ≤ (2:ℕ)^3) (Nat.pow_le_pow_right (by decide)
    (by have := E_three n;omega))

def chosen : Plan where
  V := half 1
  K := half 2
  Vbig := half_big 1
  Kpos := lt_of_lt_of_le (by decide) (half_big 2)
  Keven := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero
      (show 4*E 2 - 1 ≠ 0 by have := E_three 2;omega)
    rw [half,hk,pow_succ,mul_two];exact ⟨_,rfl⟩
  div₀ := by
    rw [half,← size_half]
    exact rows_dvd (n := 0) (r := 0) (t := 1) (by decide)
  div₁ := by
    rw [half,half,← size_half,← size_half]
    exact rows_dvd (n := 1) (r := 1) (t := 2) (by decide)
  U₀ := ⟨Jmin 0,pow_pos (by decide) _⟩
  U₁ := ⟨Jmin 1,pow_pos (by decide) _⟩
  p₀ := p 1
  p₁ := p 2
  hp₀ := p_large 1
  hp₁ := p_large 2
  R₂ := R 2
  R₃ := R 3

theorem chosen_sizes : 2*chosen.V = 2^(4*E 1) ∧ 2*chosen.K = 2^(4*E 2) :=
  ⟨(size_half 1).symm,(size_half 2).symm⟩

variable (P : Plan)
abbrev A := 2*P.V
abbrev B := 2*P.K
abbrev oldRows := P.A^2
abbrev newRows := P.B^3
theorem Apos : 0 < P.A := Nat.mul_pos (by decide) (lt_of_lt_of_le (by decide) P.Vbig)
theorem Bpos : 0 < P.B := Nat.mul_pos (by decide) P.Kpos

def shape (n : ℕ) (a : Angle) : Sizes where
  D := Twist.blocks n a.q
  U := P.U₁.val
  V := P.V
  K := P.K
  B := P.B^2
  stripes := Rows.blocks_ge n a
  even := by rw [Twist.blocks_eq];exact ⟨2*Twist.M n a.q,by ring⟩
  repeats := P.U₁.property
  many := P.Vbig
  seeds := P.Kpos
  labels := pow_pos P.Bpos _

theorem shape_ok (n : ℕ) (a : Angle) :
    (2*(P.shape n a).K)^2 = (P.shape n a).B := rfl

def firstShape (a : Angle) := (P.shape 0 a).initial P.U₀

abbrev oldType := (Fin 2 × Fin P.V) × Fin P.A
abbrev key := Fin 2 × Fin P.K
abbrev newType := P.key × P.key × P.key
theorem oldCard : Fintype.card P.oldType = P.oldRows := by
  simp only [oldType,oldRows,Fintype.card_prod,Fintype.card_fin,sq,A]
theorem newCard : Fintype.card P.newType = P.newRows := by
  simp only [newType,newRows,key,B,Fintype.card_prod,Fintype.card_fin];ring

def d₀ : Pos := ⟨P.oldRows / 2^12, Nat.div_pos
  (Nat.le_of_dvd (pow_pos P.Apos _) P.div₀) (by decide)⟩
def d₁ : Pos := ⟨P.newRows / P.oldRows,Nat.div_pos
  (Nat.le_of_dvd (pow_pos P.Bpos _) P.div₁) (pow_pos P.Apos _)⟩

theorem d₀_eq : 2^12 * P.d₀.val = P.oldRows := Nat.mul_div_cancel' P.div₀
theorem d₁_eq : P.oldRows * P.d₁.val = P.newRows := Nat.mul_div_cancel' P.div₁
theorem old_even : Even P.oldRows := (even_two.mul_right P.V).pow_of_ne_zero (by decide)
theorem new_even : Even P.newRows := (even_two.mul_right P.K).pow_of_ne_zero (by decide)

end Plan
end ToralAbC.Nested
