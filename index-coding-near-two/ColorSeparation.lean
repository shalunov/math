module

public import Roots
public import Mathlib.Algebra.Group.AddChar
public import CutForms

/-! Hankel characters, signed tests, and displacement. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 660000
noncomputable section

namespace Spectral
open Finset AddChar
variable {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K] [DecidableEq K]
variable {n : ℕ} (ψ : AddChar F K) {x₀ : F}

open CutBridge
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def color (h : ι → K) (z : K) (i j : ι) : ℝ :=
  ∑ b : Fin 3, sep (fibre h (z ^ b.val)) i j

lemma color_nn (h : ι → K) (z : K) (i j : ι) : 0 ≤ color h z i j := by
  unfold color
  apply Finset.sum_nonneg
  intro i _
  unfold sep ori
  split_ifs <;> norm_num

lemma roots_two_all {u z : K} (hu : u^2=1) (hz : z^2=1) (hn : z ≠ 1) :
    u = 1 ∨ u = z := by
  have he : 1+z=0 := by simpa using roots_two (show (1:K)^2=1 by simp) hz hn.symm
  suffices (u-1)*(u-z)=0 by simpa only [mul_eq_zero,sub_eq_zero] using this
  linear_combination hu + (1-u)*he

lemma roots_three_sq_ne {z : K} (hz : z^3=1) (hn : z ≠ 1) : z^2 ≠ 1 := by
  intro hs
  rw [pow_succ,hs,one_mul] at hz
  exact hn hz

lemma color_two (h : ι → K) (z : K) (hz : z^2=1) (hn : z ≠ 1)
    (hh : ∀ i, h i ^ 2 = 1) (i j : ι) (hne : h i ≠ h j) : color h z i j = 3 := by
  rcases roots_two_all (hh i) hz hn with hi | hi <;>
    rcases roots_two_all (hh j) hz hn with hj | hj <;>
      first | exact (hne (hi.trans hj.symm)).elim | norm_num [color, Fin.sum_univ_succ, sep,ori,hi,hj,hz,hn,Ne.symm hn]

lemma color_three (h : ι → K) (z : K) (hz : z^3=1) (hn : z ≠ 1)
    (hh : ∀ i, h i ^ 3 = 1) (i j : ι) (hne : h i ≠ h j) : color h z i j = 2 := by
  have hs := roots_three_sq_ne hz hn
  have ht := roots_three_sq hz hn
  rcases roots_three_all (hh i) hz hn with hi | hi | hi <;>
    rcases roots_three_all (hh j) hz hn with hj | hj | hj <;>
      first | exact (hne (hi.trans hj.symm)).elim | norm_num [color, Fin.sum_univ_succ, sep,ori,hi,hj,hn,Ne.symm hn,hs,Ne.symm hs,ht,Ne.symm ht]

end Spectral
