module
public import WeightedZeroPolynomial16
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
@[expose] public section
noncomputable section
open Filter Topology MeasureTheory MeromorphicOn MeromorphicAt Set Metric Real Polynomial
open scoped Classical
namespace EAC.ResultI.Weighted15.Divisor16
open EACJensen16
/-- Weierstrass polynomial built from the ACTUAL zeros, with their
orders. Interpolation at distant nodes uses the holomorphic logarithmic
moment and avoids any arbitrary enumeration or Newton/Puiseux assumption. -/
theorem analytic_zero_coeff {F:ℂ × ℂ → ℂ}{c:ℂ}{r R:ℝ}{U:Set ℂ}(op:IsOpen U)
    (rp:0<r)(lt:r<R)(an:AnalyticOnNhd ℂ F (U ×ˢ closedBall c R))
    (gap:∀b∈U,∀z∈closedBall c R,z∉ball c r→F (b,z)≠0)(k:ℕ):
    AnalyticOnNhd ℂ (fun b=>(zeroPolynomial F c R b).coeff k) U:=by
  intro b hb;let P:=zeroPolynomial F c R;let n:=(P b).natDegree
  let z:=fun i:Fin (n+1)=>((c.re+R+2+(i.val:ℝ):ℝ):ℂ)
  have inj:Function.Injective z:=by
    intro i j eq;have re:=congrArg Complex.re eq
    simp [z] at re;exact Fin.ext (by exact_mod_cast re)
  have good(i)(w)(hw:w∈closedBall c R):0<(z i-w).re:=by
    have ub:‖w-c‖≤R:=mem_closedBall_iff_norm.mp hw
    have re:=Complex.re_le_norm (w-c)
    simp only [Complex.sub_re] at re
    simp only [z,Complex.sub_re,Complex.ofReal_re];linarith [Nat.cast_nonneg (α:=ℝ) i.val]
  let A:=fun i w=>Complex.exp (moment F c R (fun u=>Complex.log (z i-u)) w)
  have aval(i)(w)(hw:w∈U):(P w).eval (z i)=A i w:=by
    have af:AnalyticOnNhd ℂ (fun u=>F (w,u)) (closedBall c R):=fun u hu=>(an _ ⟨hw,hu⟩).comp (analyticAt_const.prod analyticAt_id)
    apply eval_exp_moment af
    intro u hu zero;have pos:=good i u ((divisor _ _).supportWithinDomain ((Set.Finite.mem_toFinset _).mp hu));simp [zero] at pos
  have aA(i):AnalyticAt ℂ (A i) b:=by
    have ah:AnalyticOnNhd ℂ (fun u=>Complex.log (z i-u)) (closedBall c r):=fun u hu=>
      (analyticAt_const.sub analyticAt_id).clog (Or.inl (good i u (closedBall_subset_closedBall lt.le hu)))
    exact (analytic_moment op rp lt an gap ah b hb).cexp
  let S:Finset (Fin (n+1)):=Finset.univ
  have dg:=degree_local op rp lt an gap hb
  have eq:(fun w=>(P w).coeff k)=ᶠ[𝓝 b] (fun w=>∑i∈S,A i w*(Lagrange.basis S z i).coeff k):=by
    filter_upwards [dg,op.mem_nhds hb] with w dw hw
    have low:(P w).degree < (S.card:WithBot ℕ):=by
      rw [degree_eq_natDegree (zeroPolynomial_monic ..).ne_zero]
      change (P w).natDegree=n at dw
      change ((P w).natDegree:WithBot ℕ) < (S.card:WithBot ℕ)
      rw [dw]
      simpa [S] using (show (n:WithBot ℕ)<((n+1:ℕ):WithBot ℕ) by exact_mod_cast Nat.lt_succ_self n)
    have e:=Lagrange.eq_interpolate_of_eval_eq (f:=P w) (r:=fun i=>A i w) inj.injOn low (fun i _=>aval i w hw)
    rw [e,Lagrange.interpolate_apply,finsetSum_coeff]
    apply Finset.sum_congr rfl;intro i _;rw [coeff_C_mul]
  apply (Finset.analyticAt_fun_sum _ (fun i _=>(aA i).fun_mul analyticAt_const)).congr
  exact eq.symm
end EAC.ResultI.Weighted15.Divisor16
end
