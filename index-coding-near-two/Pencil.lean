module

public import DotChar
public import Mathlib.Algebra.Polynomial.Roots

/-! Hankel characters, signed tests, and displacement. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 660000
noncomputable section

namespace Spectral
open Finset AddChar
variable {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K] [DecidableEq K]
variable {n : ℕ} (ψ : AddChar F K) {x₀ : F}

open Polynomial

def pencil (i j : Fin n → F) : F[X] :=
  ∑ t, C (i t - j t) * X ^ t.val

def good (i j : Fin n → F) : Finset F :=
  univ \ (pencil i j).roots.toFinset

def spike (n : ℕ) (z a : F) : Fin n → F := fun t => a * z^t.val

lemma test_pencil (i j : Fin n → F) (z a : F) :
    dot i (spike n z a) - dot j (spike n z a) = a * (pencil i j).eval z := by
  simp only [pencil,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,dot,spike,
    ← Finset.sum_sub_distrib,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

lemma pencil_ne_zero {i j : Fin n → F} (h : i ≠ j) : pencil i j ≠ 0 := by
  intro hzero
  apply h
  funext r
  have hc : (pencil i j).coeff r.val = i r - j r := by
    rw [pencil,Polynomial.finsetSum_coeff, Finset.sum_eq_single r]
    · rw [coeff_C_mul_X_pow, if_pos rfl]
    · intro t _ ht
      rw [coeff_C_mul_X_pow,if_neg (fun he => ht (Fin.ext he.symm))]
    · simp
  rw [hzero,coeff_zero] at hc
  exact sub_eq_zero.mp hc.symm

lemma good_value {i j : Fin n → F} (h : i ≠ j) {z : F} (hz : z ∈ good i j) :
    (pencil i j).eval z ≠ 0 := by
  intro he
  exact (mem_sdiff.mp hz).2 (Multiset.mem_toFinset.mpr ((mem_roots (pencil_ne_zero h)).mpr he))

lemma many_good (i j : Fin n → F) (h : 2*n ≤ Fintype.card F) :
    Fintype.card F ≤ 2 * (good i j).card := by
  have he : (pencil i j).natDegree ≤ n :=
    Polynomial.natDegree_sum_le_of_forall_le univ
      (fun t : Fin n => C (i t - j t) * X ^ t.val)
      (fun i _ => (natDegree_C_mul_X_pow_le _ _).trans i.isLt.le)
  have hc := ((Multiset.toFinset_card_le (pencil i j).roots).trans
    (card_roots' (pencil i j))).trans he
  rw [good,card_sdiff_of_subset (subset_univ _),card_univ]
  omega

end Spectral
