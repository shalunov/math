module
public import TropicalThreeGate15
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
@[expose] public section
noncomputable section
open Set Metric Filter Topology Polynomial
open scoped Classical
namespace EAC.ResultI.StrictCone

/-- A polynomial-growth holomorphic coefficient on the punctured
parameter line is an actual complex polynomial, provided its finite
branch singularities are locally bounded. Used on the symmetric
coefficients of any purported clopen collection of sheets. -/
theorem entire_polynomial_growth (D:ℕ) {f:ℂ→ℂ} (hf:Differentiable ℂ f)
    {R C:ℝ} (hR:1≤R) (bound:∀z:ℂ,R≤‖z‖→‖f z‖≤C*‖z‖^D):
    ∃p:Polynomial ℂ,∀z,p.eval z=f z:=by
  induction D generalizing C f with
  | zero =>
    obtain ⟨M,cap⟩:=(isCompact_closedBall (0:ℂ) R).exists_bound_of_continuousOn hf.continuous.continuousOn
    have hb:Bornology.IsBounded (range f):=by
      apply isBounded_iff_forall_norm_le.mpr
      refine ⟨max C M,?_⟩;rintro _ ⟨z,rfl⟩
      by_cases large:R≤‖z‖
      · exact (show ‖f z‖≤C by simpa using bound z large).trans (le_max_left ..)
      · exact (cap _ (mem_closedBall_zero_iff.mpr (le_of_not_ge large))).trans (le_max_right ..)
    exact ⟨Polynomial.C (f 0),fun z=>by simpa using hf.apply_eq_apply_of_bounded hb 0 z⟩
  | succ D ih =>
    let g:=dslope f 0
    have gd:Differentiable ℂ g:=differentiableOn_univ.mp ((Complex.differentiableOn_dslope (c:=0) (s:=univ) univ_mem).mpr hf.differentiableOn)
    have eq (z:ℂ): z*g z=f z-f 0:=by simpa [g] using sub_smul_dslope f 0 z
    have cap (z:ℂ) (hr:R≤‖z‖):‖g z‖≤(C+‖f 0‖)*‖z‖^D:=by
      have one:1≤‖z‖:=hR.trans hr
      have pos:0<‖z‖:=lt_of_lt_of_le zero_lt_one one
      apply le_of_mul_le_mul_left _ pos
      calc ‖z‖*‖g z‖=‖f z-f 0‖:=by rw [←norm_mul,eq]
           _≤ C*‖z‖^(D+1)+‖f 0‖:=(norm_sub_le ..).trans (add_le_add (bound z hr) le_rfl)
           _≤ C*‖z‖^(D+1)+‖f 0‖*‖z‖^(D+1):=by have:=one_le_pow₀ one (n:=D+1);gcongr;exact le_mul_of_one_le_right (norm_nonneg _) this
           _=‖z‖*((C+‖f 0‖)*‖z‖^D):=by rw [pow_succ];ring
    obtain ⟨p,hp⟩:=ih gd cap
    exact ⟨X*p+Polynomial.C (f 0),fun z=>by simp only [eval_add,eval_mul,eval_X,hp,eval_C,eq,sub_add_cancel]⟩

theorem finite_puncture_polynomial (S:Finset ℂ) (f:ℂ→ℂ)
    (hol:∀z∉S,DifferentiableAt ℂ f z)
    (cap:∀z∈S,∃C:ℝ,∀ᶠ u in 𝓝 z, u∉S → ‖f u‖≤C)
    (atInf:∃D:ℕ,∃R C:ℝ,∀z∉S,R≤‖z‖→‖f z‖≤C*‖z‖^D):
    ∃p:Polynomial ℂ,∀z∉S,p.eval z=f z:=by
  classical
  let F (z:ℂ):=if z∈S then limUnder (𝓝[≠] z) f else f z
  have same (z:ℂ) (nz:z∉S):F z=f z:=by simp [F,nz]
  have no (x:ℂ):∀ᶠ z in 𝓝 x,z∉S.erase x:=((S.erase x).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp))
  have diff:Differentiable ℂ F:=by
    intro x
    by_cases hx:x∈S
    · obtain ⟨C,bnd⟩:=cap x hx
      have on:∀ᶠ z in 𝓝 x,z≠x → z∉S:=by filter_upwards [no x] with z hz nz;simpa [Finset.mem_erase,nz] using hz
      let U:={z:ℂ|z≠x → z∉S ∧ ‖f z‖≤C}
      have Ux:U∈𝓝 x:=by filter_upwards [on,bnd] with z hz h;exact fun n=>⟨hz n,h (hz n)⟩
      have d:DifferentiableOn ℂ f (U \ {x}):=fun z hz=>(hol z (hz.1 hz.2).1).differentiableWithinAt
      have b:BddAbove (norm ∘ f '' (U \ {x})):=by refine ⟨C,?_⟩;rintro _ ⟨z,hz,rfl⟩;exact (hz.1 hz.2).2
      apply (Complex.differentiableOn_update_limUnder_of_bddAbove Ux d b).differentiableAt Ux |>.congr_of_eventuallyEq
      filter_upwards [on] with z h
      by_cases zx:z=x
      · subst z;simp [F,hx]
      · simp [F,h zx,Function.update_of_ne zx]
    · apply (hol x hx).congr_of_eventuallyEq;filter_upwards [S.finite_toSet.isClosed.isOpen_compl.mem_nhds hx] with z hz;exact same z hz
  obtain ⟨D,R,C,h⟩:=atInf
  obtain ⟨A,aa⟩:=S.finite_toSet.isCompact.exists_bound_of_continuousOn (continuous_id (X:=ℂ)).continuousOn
  obtain ⟨p,pp⟩:=entire_polynomial_growth D diff (R:=max (max R 1) (A+1)) (C:=C) (by grind) (fun z hz=>by
    have nz:z∉S:=by intro mem;have := aa z mem;change ‖z‖≤A at this;grind
    simpa [same z nz] using h z nz (by grind))
  exact ⟨p,fun z nz=>(pp z).trans (same z nz)⟩

end EAC.ResultI.StrictCone
end
