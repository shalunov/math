module
public import WeightedCoefficientBank16
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
@[expose] public section
noncomputable section
open Set Matrix AddMonoidAlgebra Finset
open scoped Classical
namespace EAC.ResultI.Weighted15.Wronskian16
variable {ι J K:Type} [Fintype ι] [Fintype J] [DecidableEq ι] [DecidableEq J] [Field K] {b:ℕ}

open Filter
theorem near_degree (l:ℕ→ℕ)(m:ℕ)(pos:0<l 0)(growth:∀s,l s≤(s+1)^m)
    {r:ℝ}(rr:1<r):∃s:ℕ,(l (s+1):ℝ)≤r*l s:=by
  by_contra! bad
  have rp:0<r:=lt_trans zero_lt_one rr
  have low (s:ℕ):r^s≤(l s:ℝ):=by
    induction s with
    | zero=>rw [pow_zero];exact_mod_cast pos
    | succ s ih=>rw [pow_succ,mul_comm];exact (mul_le_mul_of_nonneg_left ih rp.le).trans (bad s).le
  have eps:0<r⁻¹/2:=by positivity
  obtain ⟨N,hN⟩:=eventually_atTop.1 ((isLittleO_pow_const_const_pow_of_one_lt (R:=ℝ) m rr).bound eps)
  have hi:=hN (N+1) (Nat.le_succ N)
  simp only [Real.norm_eq_abs,abs_of_nonneg (show 0≤((N+1:ℕ):ℝ)^m by positivity),abs_of_nonneg (pow_nonneg rp.le _)] at hi
  rw [pow_succ r] at hi
  have g:(l N:ℝ)≤((N+1:ℕ):ℝ)^m:=by exact_mod_cast growth N
  have e:r⁻¹/2*(r^N*r)=r^N/2:=by field_simp
  rw [e] at hi
  have h:=low N;have pp:0<r^N:=pow_pos rp N;linarith

variable {F:Type} [Field F] [Algebra F K]
theorem choose_coefficient_spans (v:J→K){d:ℕ}(pd:0<d):
    ∃s:ℕ,let l:=Module.finrank F (coeffSpan F v s)
         let k:=Module.finrank F (coeffSpan F v (s+1))
         0<l ∧ 0<k ∧ k*d^2≤l*(d^2+1):=by
  let r:ℝ:=1+(d:ℝ)⁻¹^2
  have dp:0<(d:ℝ):=by exact_mod_cast pd
  have rr:1<r:=by dsimp [r];linarith [show 0<(d:ℝ)⁻¹^2 by positivity]
  obtain ⟨s,hs⟩:=near_degree (fun s=>Module.finrank F (coeffSpan F v s)) (Fintype.card J)
    (coeff_dim v 0).1 (fun s=>(coeff_dim v s).2) rr
  refine ⟨s,(coeff_dim v s).1,(coeff_dim v (s+1)).1,?_⟩
  dsimp [r] at hs
  have q:=mul_le_mul_of_nonneg_right hs (sq_nonneg (d:ℝ))
  have he:(1+(d:ℝ)⁻¹^2)*(Module.finrank F (coeffSpan F v s):ℝ)*(d:ℝ)^2=
      (Module.finrank F (coeffSpan F v s):ℝ)*((d:ℝ)^2+1):=by field_simp <;> ring
  rw [he] at q
  exact_mod_cast q
end EAC.ResultI.Weighted15.Wronskian16
end
