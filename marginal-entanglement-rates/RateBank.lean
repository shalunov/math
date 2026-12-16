module

public import RateGrid
public import RateTensor
public import BellDistill
public import BellSide

@[expose] public section

/-! Combining Bell resources in a singlet bank. Operational trace distance
is tested on the entire bank; subsequent processing and arbitrary side
information independent of the bank can be included in that test. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Marginal.Seed
open Marginal.Hash
variable {X J I : Type} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]
    [Fintype I] [DecidableEq I]
lemma word_pure (I : Type) [Fintype I] [DecidableEq I] :
    ∃ v : Pair I → ℂ, UnitVec v ∧ density 0 0 = pure v := by
  let r := Real.sqrt (Fintype.card (Word I))
  let v (a : Pair I) := ket 0 0 a.1 a.2 / (r:ℂ)
  have h : (r:ℂ)*(r:ℂ) = Fintype.card (Word I) := by
    rw [← sq];exact_mod_cast Real.sq_sqrt (show 0 ≤ (Fintype.card (Word I):ℝ) by positivity)
  have he : density 0 0 = pure v := by
    ext a b
    simp only [density,of_apply,projector,outer,pure,v,star_div₀,div_mul_div_comm,
      Complex.star_def,map_div₀,Complex.conj_ofReal,h]
  refine ⟨v,?_,he⟩
  have z := trace_re (density_state (0:Word I) 0)
  rw [he] at z
  simpa only [UnitVec,pure,Matrix.trace,diag_apply,of_apply,mul_comm] using z

lemma tensor_copy_pure (J : Type) [Fintype J] [DecidableEq J] (v : X → ℂ) :
    tensor (D:=fun _ : J => X) (fun _ => pure v) = pure (repeated J v) := by
  ext a b
  simp only [repeated_pure,tensor,of_apply]

theorem bank_close {v : X → ℂ} (hv : UnitVec v) (ρ : J → Op X)
    (hs : ∀ j, State (ρ j)) {ε : ℝ} (h : ∀ j, close (ρ j) (pure v) ε)
    {t : ℝ} (ht : 0<t) (ht1 : t ≤ 1) (hε : Fintype.card J * ε ≤ t^2) :
    close (tensor (D:=fun _ => X) ρ) (tensor (D:=fun _ : J => X) (fun _ => pure v)) (2*t) := by
  rw [tensor_copy_pure]
  apply close_of_infidelity (unit_repeated J hv) (tensor_state ρ hs) ht ht1
  rw [← tensor_copy_pure]
  refine (tensor_union (D:=fun _ : J => X) (fun _ => pure v) (fun _ => project_pure hv)
    (tensor_state ρ hs)).trans (le_trans (b:=∑ _ : J, ε) ?_ ?_)
  · apply sum_le_sum
    intro j _
    rw [← marginal_prob,tensor_single ρ hs]
    exact infidelity_of_close hv (h j)
  rwa [sum_const,card_univ,nsmul_eq_mul]

/-- Arbitrary response on the supply state, presented by its action
on binary effects. Every trace-preserving quantum channel has this
property. The main input, fixed independently, is part of its context. -/
def Process {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (F : Op X → Op Y) :=
  (∀ σ, State σ → State (F σ)) ∧ ∀ E, 0 ≤ E → E ≤ 1 →
    ∃ A, 0 ≤ A ∧ A ≤ 1 ∧ ∀ σ, State σ → prob (F σ) E = prob σ A

variable {Y : Type} [Fintype Y] [DecidableEq Y]

theorem Process.contract {F : Op X → Op Y} (h : Process F) {ρ σ : Op X}
    (hs : State ρ) (ht : State σ) {ε : ℝ} (he : close ρ σ ε) : close (F ρ) (F σ) ε := by
  intro E hE hB
  obtain ⟨A,ha,hb,hz⟩ := h.2 E hE hB
  rw [hz ρ hs,hz σ ht]
  exact he A ha hb

lemma close_add {ρ σ τ : Op X} {ε δ : ℝ} (h : close ρ σ ε) (g : close σ τ δ) :
    close ρ τ (ε+δ) := fun E a b => (abs_sub_le _ _ _).trans (add_le_add (h E a b) (g E a b))

lemma close_weaken {ρ σ : Op X} {ε δ : ℝ} (h : close ρ σ ε) (g : ε ≤ δ) :
    close ρ σ δ := fun E a b => (h E a b).trans g

#print axioms bank_close
#print axioms Process.contract
end Marginal.Seed
end
