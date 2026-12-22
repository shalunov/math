module
public import WeightedResidualGerms16
public import Mathlib.Analysis.Complex.Liouville
@[expose] public section
noncomputable section
open Set Filter Topology Polynomial Algebra AddMonoidAlgebra Matrix Metric
open scoped Classical
namespace EAC.ResultI.Weighted15.Leaf16.Spread.OldArc
open Count.HP.Path.Relative.Slab Clock Wronskian16 StrictCone
variable {R:Type}[CommRing R][IsDomain R][Algebra ℂ R]{b k:ℕ}{x y:Fin k→R}
theorem weight_norm (p:OldArc x y)(z:Fin b→R)(a:Row b)(w:ℂ)(X:ℝ)(bd:∀i,‖p.η w (z i)‖≤X):
    ‖p.η w (weightArg z a)‖≤(∑i,‖(a i:ℂ)‖)*X:=by
  unfold weightArg;rw [map_sum];apply (norm_sum_le ..).trans;rw [Finset.sum_mul];apply Finset.sum_le_sum;intro i _
  rw [map_zsmul,zsmul_eq_mul,norm_mul];gcongr;exact bd i
theorem scalar_bound {K:Type}[Field K]{g:R[X]→+*K}{v:K}(q:Display g v)(p:OldArc x y)(w:ℂ)(T₀:ℝ)
    (tp:0<T₀)(num:‖p.poly q.num w‖≤T₀)(den:T₀⁻¹≤‖p.poly q.den w‖):
    ‖p.scalar q w‖≤T₀^2:=by
  change ‖_/_‖≤_;rw [norm_div,div_eq_mul_inv,pow_two];apply mul_le_mul num _ (by positivity) tp.le
  exact (inv_le_inv₀ (lt_of_lt_of_le (inv_pos.mpr tp) den) (inv_pos.mpr tp)).mpr den |>.trans (by simp)
def spanMax {K:Type}[Field K](P:LaurentRing K b):ℝ:=∑a∈P.coeff.support,∑i,‖(a i:ℂ)‖
theorem cost_bound (B:DifferentialLeaf R)(z:Fin b→R)(P:LaurentRing (T B.L) b)(p:OldArc x y)(w:ℂ)(X t:ℝ)
    (xp:0≤X)(tp:0<t)(bg:∀i,‖p.η w (z i)‖≤X)
    (good:∀a∈P.coeff.support,let q:=displayTime B (P.coeff a);‖p.poly q.num w‖≤t ∧ t⁻¹≤‖p.poly q.den w‖):
    ‖valF B z P p w‖≤P.coeff.support.card*t^2*Real.exp (spanMax P*X):=by
  unfold valF;apply (norm_sum_le ..).trans
  calc _≤∑_a∈P.coeff.support,t^2*Real.exp (spanMax P*X):=by
          apply Finset.sum_le_sum;intro a ha;rw [norm_mul,Complex.norm_exp]
          apply mul_le_mul (scalar_bound _ _ _ _ tp (good a ha).1 (good a ha).2) _ (Real.exp_pos _).le (sq_nonneg _)
          apply Real.exp_le_exp.mpr
          apply (Complex.re_le_norm _).trans ((weight_norm p z a w X bg).trans _)
          gcongr;exact Finset.single_le_sum (f:=fun v:Row b=>∑i,‖(v i:ℂ)‖) (fun i _=>by positivity) ha
       _=_:=by simp;ring
/-- Cauchy on a translated disc; upper jets at any point of the inner disc come
from actual function norms on the doubled disc, not assumptions on derivatives. -/
theorem translated_cauchy {f:ℂ→ℂ}{r K:ℝ}(rp:0<r)(an:AnalyticOnNhd ℂ f (closedBall 0 (2*r)))
    (bd:∀s∈closedBall (0:ℂ) (2*r),‖f s‖≤K)(m:ℕ)(s:ℂ)(hs:s∈closedBall (0:ℂ) r):
    ‖iteratedDeriv m f s‖≤m.factorial*K/r^m:=by
  have inc:closedBall s r⊆closedBall (0:ℂ) (2*r):=by
    intro w hw;apply mem_closedBall.mpr;linarith [dist_triangle w s (0:ℂ),mem_closedBall.mp hw,mem_closedBall.mp hs]
  have d:=an.mono inc
  apply Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le _ rp
  · exact d.differentiableOn.diffContOnCl_ball Subset.rfl
  · intro w hw;exact bd w (inc (sphere_subset_closedBall hw))
end EAC.ResultI.Weighted15.Leaf16.Spread.OldArc
end
