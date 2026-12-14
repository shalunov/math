module

public import FiniteFourier
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Algebra.CharP.Defs

/-! Hankel characters, signed tests, and displacement. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 660000
noncomputable section

namespace Spectral
open Finset AddChar
variable {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K] [DecidableEq K]
variable {n : ℕ} (ψ : AddChar F K) {x₀ : F}

def dot (i b : Fin n → F) := ∑ t, i t * b t

lemma char_cancel (x y : F) : ψ x = ψ y ↔ ψ (x-y)=1 := by
  constructor
  · intro h
    calc
      _ = ψ x * ψ (-y) := by rw [sub_eq_add_neg,ψ.map_add_eq_mul]
      _ = 1 := by rw [h,← ψ.map_add_eq_mul,add_neg_cancel,ψ.map_zero_eq_one]
  · intro h
    calc
      _ = ψ (x-y+y) := by rw [sub_add_cancel]
      _ = _ := by rw [ψ.map_add_eq_mul,h,one_mul]

lemma char_exp {p : ℕ} [CharP F p] (y : F) : ψ y ^ p = 1 := by
  rw [← ψ.map_nsmul_eq_pow,nsmul_eq_mul,CharP.cast_eq_zero F p,zero_mul,ψ.map_zero_eq_one]

lemma dot_sep (hx : ψ x₀ ≠ 1) (i j : Fin n → F) (hne : i ≠ j) :
    ∃ b, ψ (dot i b) ≠ ψ (dot j b) := by
  obtain ⟨r,hr⟩ : ∃ r, i r ≠ j r := not_forall.mp (fun h => hne (funext h))
  let v := x₀ / (i r - j r)
  let b := fun t : Fin n => if t = r then v else (0 : F)
  have hs : dot i b - dot j b = x₀ := by
    rw [dot,dot,← Finset.sum_sub_distrib,Finset.sum_eq_single r]
    · simp only [b,ite_true,← sub_mul]
      exact mul_div_cancel₀ _ (sub_ne_zero.mpr hr)
    · intro t _ ht
      simp [b,ht]
    · simp
  exact ⟨b,by rw [ne_eq,char_cancel,hs];exact hx⟩

def dotPair (hx : ψ x₀ ≠ 1) (hc : (Fintype.card F : K) ≠ 0) (n : ℕ) :
    Pairing (Fin n → F) K where
  value i b := ψ (dot i b)
  card := by
    simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
    exact pow_ne_zero _ hc
  zero := by intro i; simp [dot]
  add := by intro i a b; simp [dot, mul_add,Finset.sum_add_distrib,ψ.map_add_eq_mul]
  symmetry := by intro i j; simp [dot,mul_comm]
  separate := dot_sep ψ hx

end Spectral
