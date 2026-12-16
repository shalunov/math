module

public import RepairBasis
public import SeedState
public import Mathlib.Tactic.Module

@[expose] public section

/-! Operational trace distance from a pure target via a two-projector
quadratic identity. No spectral axiom or dimension-dependent bound. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Marginal.Seed
open Physical
variable {X : Type} [Fintype X] [DecidableEq X]

def UnitVec (v : X → ℂ) : Prop := ∑ i,star (v i)*v i=1

lemma pure_herm (v : X → ℂ) : (pure v)ᴴ = pure v := by
  ext i j;simp [pure,mul_comm]

lemma pure_square {v : X → ℂ} (h : UnitVec v) : pure v * pure v = pure v := by
  unfold UnitVec at h
  ext a b
  simp only [pure,of_apply,Matrix.mul_apply]
  calc
    _ = (∑ j,star (v j)*v j) * (v a * star (v b)) := by
      rw [Finset.sum_mul]
      apply sum_congr rfl;intro j _;ring
    _ = _ := by rw [h,one_mul]

lemma pure_valid {v : X → ℂ} (h : UnitVec v) : State (pure v) ∧ pure v ≤ 1 := by
  have hn := (posSemidef_conjTranspose_mul_self (pure v)).nonneg
  rw [pure_herm,pure_square h] at hn
  refine ⟨⟨hn,?_⟩,projector_subunit (pure_herm _) (pure_square h)⟩
  rw [p_identity]
  have ht : Matrix.trace (pure v) = 1 := by
    simpa only [UnitVec,Matrix.trace,diag_apply,pure,of_apply,mul_comm] using h
  rw [ht];rfl

lemma prob_real {ρ E : Op X} (h : 0 ≤ ρ) (he : 0 ≤ E) :
    (prob ρ E : ℂ) = Matrix.trace (ρ * E) := by
  have hh : star (Matrix.trace (ρ * E)) = Matrix.trace (ρ * E) := by
    rw [← trace_conjTranspose,conjTranspose_mul,he.posSemidef.isHermitian.eq,
      h.posSemidef.isHermitian.eq,trace_mul_comm]
  have hi := congrArg Complex.im hh
  simp only [Complex.star_def,Complex.conj_im] at hi
  apply Complex.ext
  · rfl
  · rw [Complex.ofReal_im];linarith

lemma project_eq {v : X → ℂ} (h : UnitVec v) {ρ : Op X} (hρ : State ρ) :
    substate (pure v) ρ = prob ρ (pure v) • pure v := by
  rw [substate,pure_herm]
  ext a b
  rw [Matrix.smul_apply,Complex.real_smul,prob_real hρ.1 (pure_valid h).1.1]
  simp only [pure,of_apply,Matrix.mul_apply,Matrix.trace,diag_apply,Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _
  ring

lemma quadratic (P ρ : Op X) (t : ℝ) :
    substate (P+(t-1) • (1:Op X)) ρ =
    t • substate P ρ + (1-t) • substate (1-P) ρ - (t*(1-t)) • ρ := by
  simp only [substate,conjTranspose_add,conjTranspose_sub,conjTranspose_smul,star_trivial,
    conjTranspose_one,add_mul,mul_add,mul_sub,sub_mul,Matrix.smul_mul,Matrix.mul_smul,
    one_mul,mul_one]
  module

lemma prob_quadratic (P ρ E : Op X) (t : ℝ) :
    prob (substate (P+(t-1) • (1:Op X)) ρ) E =
      t*prob (substate P ρ) E + (1-t)*prob (substate (1-P) ρ) E - (t*(1-t))*prob ρ E := by
  rw [quadratic]
  simp [prob,Matrix.sub_mul,Matrix.add_mul,Matrix.smul_mul,trace_smul]

#print axioms project_eq
#print axioms prob_quadratic
end Marginal.Seed
end
