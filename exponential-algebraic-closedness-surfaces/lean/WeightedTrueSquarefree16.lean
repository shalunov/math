module
public import WeightedSquareRecurrence16
@[expose] public section
noncomputable section
open Set Filter Topology Matrix Polynomial
open scoped Classical
namespace EAC.ResultI.Weighted15.Divisor16
theorem analytic_det {m:ℕ}{A:ℂ→Matrix (Fin m) (Fin m) ℂ}{b:ℂ}
    (h:∀i j,AnalyticAt ℂ (fun x=>A x i j) b):AnalyticAt ℂ (fun x=>(A x).det) b:=by
  simp only [Matrix.det_apply]
  apply Finset.analyticAt_fun_sum;intro _ _
  apply AnalyticAt.const_smul
  apply Finset.analyticAt_fun_prod;intro _ _;apply h
theorem analytic_recovery {p:ℕ→ℂ→ℂ}{b:ℂ}(h:∀k,AnalyticAt ℂ (p k) b)(m:ℕ)(i:Fin m)
    (nz:(hankel (fun k=>p k b) m).det≠0):AnalyticAt ℂ (fun w=>recovery (fun k=>p k w) m i) b:=by
  unfold recovery
  change AnalyticAt ℂ (fun w:ℂ=>(hankel (fun k=>p k w) m).cramer (fun j=> -p (j.val+m) w) i / (hankel (fun k=>p k w) m).det) b
  apply AnalyticAt.fun_div (f:=fun w:ℂ=>(hankel (fun k=>p k w) m).cramer (fun j=> -p (j.val+m) w) i) (g:=fun w:ℂ=>(hankel (fun k=>p k w) m).det) _ _ nz
  · simp only [Matrix.cramer_apply]
    apply analytic_det;intro u v
    by_cases same:i=v
    · subst v;simp only [Matrix.updateCol_self];exact (h _).neg
    · simpa [Matrix.updateCol,Function.update_of_ne (Ne.symm same),hankel] using h (u.val+v.val)
  · exact analytic_det (fun u v=>h (u.val+v.val))
theorem square_simple (S:Finset ℂ){z:ℂ}(hz:z∈S):(squareBank S).derivative.eval z≠0:=by
  have rew:squareBank S=(X-C z)*squareBank (S.erase z):=(Finset.mul_prod_erase S _ hz).symm
  rw [rew,Polynomial.derivative_mul]
  simpa using ((square_root (S.erase z) z).not.mpr (by simp))
theorem square_read {m:ℕ}(S:Finset ℂ)(sz:S.card=m)(d:ℂ→ℂ)(nz:∀u∈S,d u≠0)(z:ℂ):
    (squareBank S).eval z=z^m+∑i:Fin m,recovery (fun k=>∑u∈S,d u*u^k) m i*z^i.val:=by
  have top:(squareBank S).coeff m=1:=by simpa [←sz,←square_degree S] using (square_monic S).coeff_natDegree
  rw [eval_eq_sum_range,square_degree,sz,Finset.sum_range_succ,top,one_mul,←Fin.sum_univ_eq_sum_range,add_comm]
  congr 1;apply Finset.sum_congr rfl;intro i _;rw [recovered S sz d nz i]
end EAC.ResultI.Weighted15.Divisor16
end
