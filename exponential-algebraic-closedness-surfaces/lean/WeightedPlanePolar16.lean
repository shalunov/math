module
public import WeightedFourHermitian16
public import WeightedPhysicalPullback16
@[expose] public section
noncomputable section
open Set Filter Topology Function MeasureTheory Complex
open scoped Classical ComplexConjugate
namespace EAC.ResultI.Weighted15.Divisor16.AffineSlice
open Fan
abbrev a0 : Plane:=(1,0)
abbrev a1 : Plane:=(0,1)
theorem planeSecond {f:Plane→ℝ}{x:Plane}(s:ContDiffAt ℝ 2 f x)(u v:Plane):
    second f x u v=fderiv ℝ (fderiv ℝ f) x u v:=by
  have d:=(s.fderiv_right (m:=1) (by decide)).differentiableAt one_ne_zero
  exact congrArg (fun L:Plane→L[ℝ]ℝ=>L u) (((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x d.hasFDerivAt).fderiv)
theorem selfLevi {f:Plane→ℝ}{x:Plane}(s:ContDiffAt ℝ 2 f x)(u:Plane):levi4 f x u u=(curveLevi f x u:ℂ):=by
  rw [levi4];simp only [planeSecond s,s.isSymmSndFDerivAt (by simp) u (I•u),sub_self,ofReal_zero,mul_zero,add_zero];rfl
theorem realCross {f:Plane→ℝ}{x:Plane}(s:ContDiffAt ℝ 2 f x)(u v:Plane):
    2*(levi4 f x u v).re=curveLevi f x (u+v)-curveLevi f x u-curveLevi f x v:=by
  simp only [levi4,planeSecond s,curveLevi,add_re,ofReal_re,I_mul_re,ofReal_im,neg_zero,add_zero,
    smul_add,map_add,ContinuousLinearMap.add_apply]
  rw [s.isSymmSndFDerivAt (by simp) v u,s.isSymmSndFDerivAt (by simp) (I • v) (I • u)];ring
theorem imagCross {f:Plane→ℝ}{x:Plane}(s:ContDiffAt ℝ 2 f x)(u v:Plane):
    2*(levi4 f x u v).im=curveLevi f x (u+I • v)-curveLevi f x u-curveLevi f x v:=by
  simp only [levi4,planeSecond s,curveLevi,add_im,ofReal_im,I_mul_im,ofReal_re,zero_add,
    smul_add,smul_smul,I_mul_I,neg_one_smul,map_neg,map_add,ContinuousLinearMap.add_apply,ContinuousLinearMap.neg_apply,neg_neg]
  rw [s.isSymmSndFDerivAt (by simp) (I • v) u,s.isSymmSndFDerivAt (by simp) v (I • u)];ring
theorem complex_read {f:Plane→ℝ}{x:Plane}(s:ContDiffAt ℝ 2 f x)(c:ℂ)(u v:Plane):
    levi4 f x u v=∑j:Fin 4,(coeff c f x j:ℂ)*read (steps c j) u*conj (read (steps c j) v):=by
  have p:=realCross s u v;have q:=imagCross s u v
  simp only [read_levis c f x] at p q
  have plus(d):read d (u+v)=read d u+read d v:=by simp [read];ring
  have ip(d):read d (u+I • v)=read d u+I*read d v:=by simp [read,smul_eq_mul];ring
  simp only [plus,ip] at p q
  simp only [Fin.sum_univ_four,←normSq_eq_norm_sq,normSq_apply,Complex.add_re,Complex.add_im,I_mul_re,I_mul_im] at p q
  apply Complex.ext <;>simp only [Fin.sum_univ_four,add_re,add_im,Complex.mul_re,Complex.mul_im,ofReal_re,ofReal_im,conj_re,conj_im,zero_mul,sub_zero,add_zero]
  · linear_combination p/2
  · linear_combination q/2
end EAC.ResultI.Weighted15.Divisor16.AffineSlice
end
