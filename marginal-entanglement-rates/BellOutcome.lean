module

public import BellSplit
public import BellTail
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Measurement, communicated syndromes and local Pauli corrections.
The only normalization used below is 1/N³ from the input word density
and 1/N² from the two Walsh transforms. Summing over every branch gives
a normalized Bell state even for uncorrectable errors. -/
open Matrix Finset
noncomputable section
namespace Marginal.Hash
variable {D : Type} [Fintype D] [DecidableEq D]
abbrev Pair (D : Type) := Word D × Word D

def remainingX (C : Code D) (x : Word (Raw D)) := bitOut C.G x + C.bit (bitRead C.F x)
def remainingY (C : Code D) (y : Word (Raw D)) :=
  phaseOut C.F y + C.phase (phaseRead C.F C.G y)

lemma correct (x y u v a b : Word D) :
    sign (a ⬝ᵥ v) * ket x y a (b+u) = ket (x+u) (y+v) a b := by
  have h : b+u = a+x ↔ b = a+(x+u) := by
    constructor
    · intro e
      simpa only [add_assoc,word_double,add_zero] using congrArg (fun z => z+u) e
    · intro e;rw [e,add_assoc,add_assoc,word_double,add_zero]
  simp only [ket,h,dotProduct_add,sign_add,mul_ite,zero_mul,mul_comm]

def corrected (C : Code D) (x y : Word (Raw D)) (s t h l : Word D) (a : Pair D) :=
    sign (a.1 ⬝ᵥ C.phase (h+l)) *
    branch C x y s t h l a.1 (a.2+C.bit (s+t))

lemma corrected_exact (C : Code D) (x y : Word (Raw D)) (s t h l : Word D) (a : Pair D) :
    corrected C x y s t h l a =
      if t=s+bitRead C.F x ∧ l=h+phaseRead C.F C.G y then
        sign (s ⬝ᵥ right y)*sign (right (left x) ⬝ᵥ l)*
        Fintype.card (Word D)*ket (remainingX C x) (remainingY C y) a.1 a.2
      else 0 := by
  rw [corrected,branch_exact]
  simp only [xor_test]
  by_cases h1 : s+t=bitRead C.F x <;> by_cases h2 : h+l=phaseRead C.F C.G y <;>
      simp only [h1,h2,ite_true,ite_false,mul_zero,true_and,false_and,remainingX,remainingY]
  rw [← correct]; ring

def outer (x y : Word D) (a b : Pair D) :=
  ket x y a.1 a.2 * star (ket x y b.1 b.2)

lemma corrected_outer (C : Code D) (x y : Word (Raw D)) (s t h l : Word D) (a b : Pair D) :
    corrected C x y s t h l a * star (corrected C x y s t h l b) =
    if t=s+bitRead C.F x then
      if l=h+phaseRead C.F C.G y then
        (Fintype.card (Word D):ℂ)^2 * outer (remainingX C x) (remainingY C y) a b
      else 0 else 0 := by
  rw [corrected_exact,corrected_exact]
  by_cases h1 : t=s+bitRead C.F x <;> by_cases h2 : l=h+phaseRead C.F C.G y <;>
    simp only [h1,h2,ite_true,ite_false,true_and,false_and,star_zero,zero_mul,star_mul,
      sign_star,star_natCast,outer]
  have hx := sign_sq (s ⬝ᵥ right y)
  have hy := sign_sq (right (left x) ⬝ᵥ (h + phaseRead C.F C.G y))
  conv_rhs => rw [← one_mul (_^2 * _),← hx]
  conv_rhs => rw [← one_mul (_ * (_^2 * _)),← hy]
  ring

def relay (C : Code D) (x y : Word (Raw D)) (a b : Pair D) :=
  (∑ s, ∑ h, ∑ t, ∑ l,
    corrected C x y s t h l a * star (corrected C x y s t h l b)) /
    (Fintype.card (Word D):ℂ)^5

def projector (x y : Word D) (a b : Pair D) :=
  outer x y a b / (Fintype.card (Word D) : ℂ)

lemma relay_exact (C : Code D) (x y : Word (Raw D)) :
    relay C x y = projector (remainingX C x) (remainingY C y) := by
  funext a b
  have h : (Fintype.card (Word D) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simp only [relay,corrected_outer,Finset.sum_ite_irrel,sum_const_zero,sum_ite_eq',mem_univ,ite_true,sum_const,
    card_univ,nsmul_eq_mul,projector]
  field_simp

theorem perfect_relay {k : ℕ} {C : Code D} (hc : Works C k) (a : Raw D → Label)
    (ha : count a ≤ k) :
    relay C (Prod.fst ∘ a) (Prod.snd ∘ a) = projector 0 0 := by
  have h1 := (count_proj Prod.fst rfl a).trans ha
  have h2 := (count_proj Prod.snd rfl a).trans ha
  rw [relay_exact,remainingX,remainingY,hc.1 _ h1,hc.2 _ h2,word_double,word_double]

#print axioms perfect_relay
end Marginal.Hash
end
