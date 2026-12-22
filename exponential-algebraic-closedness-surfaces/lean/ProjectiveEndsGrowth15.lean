module
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Lagrange
@[expose] public section
noncomputable section
open Set Polynomial Complex
namespace EAC.ResultI.Pivot15.Ends
/-- Polynomial-growth Liouville on each entire coordinate line. Only
a bound outside the unit disk is required. -/
theorem line_polynomial (d:ℕ) (f:ℂ→ℂ) (hol:Differentiable ℂ f)
    (growth:∃M:ℝ,0≤M ∧ ∀z:ℂ,1≤‖z‖→‖f z‖≤M*‖z‖^d):
    ∃p:ℂ[X],p.natDegree≤d ∧ ∀z,f z=p.eval z:=by
  induction d generalizing f with
  | zero=>
    obtain ⟨M,_,bound⟩:=growth
    obtain ⟨L,small⟩:=(isCompact_closedBall (0:ℂ) 1 |>.image hol.continuous).isBounded.exists_norm_le
    have all:Bornology.IsBounded (range f):=isBounded_iff_forall_norm_le.mpr ⟨max M L,by
      rintro _ ⟨z,rfl⟩
      by_cases hz:1≤‖z‖
      · exact (by simpa using bound z hz : ‖f z‖≤M).trans (le_max_left ..)
      apply le_trans _ (le_max_right ..)
      exact small _ ⟨z,by simpa [Metric.mem_closedBall,dist_zero_right] using (le_of_not_ge hz),rfl⟩⟩
    obtain ⟨c,eq⟩:=hol.exists_const_forall_eq_of_bounded all
    exact ⟨C c,by simp,fun z=>(eq z).trans (eval_C.symm)⟩
  | succ d ih=>
    obtain ⟨M,M0,bound⟩:=growth
    let g:=dslope f 0
    have gh:Differentiable ℂ g:=differentiableOn_univ.mp ((Complex.differentiableOn_dslope (by simp)).mpr hol.differentiableOn)
    have eq (z:ℂ):z*g z=f z-f 0:=by simpa [g,smul_eq_mul] using sub_smul_dslope f 0 z
    have gb:∃C:ℝ,0≤C ∧ ∀z:ℂ,1≤‖z‖→‖g z‖≤C*‖z‖^d:=by
      refine ⟨M+‖f 0‖,by positivity,?_⟩
      intro z hz
      apply (mul_le_mul_iff_right₀ (lt_of_lt_of_le zero_lt_one hz)).mp
      rw [←norm_mul,eq]
      have one:1≤‖z‖^(d+1):=one_le_pow₀ hz
      have h0:‖f 0‖≤‖f 0‖*‖z‖^(d+1):=le_mul_of_one_le_right (norm_nonneg _) one
      calc
        ‖f z-f 0‖ ≤ ‖f z‖+‖f 0‖:=norm_sub_le .. 
        _ ≤ M*‖z‖^(d+1)+‖f 0‖*‖z‖^(d+1):=add_le_add (bound z hz) h0
        _ = _:=by ring
    obtain ⟨p,pd,pg⟩:=ih g gh gb
    refine ⟨C (f 0)+X*p,?_,?_⟩
    · apply (natDegree_add_le ..).trans
      rw [max_le_iff];refine ⟨by simp,?_⟩
      exact natDegree_mul_le.trans (by simp;omega)
    intro z;rw [eval_add,eval_C,eval_mul,eval_X,←pg,eq];ring
end EAC.ResultI.Pivot15.Ends
end
