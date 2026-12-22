module
public import StrictLogWall16
public import OrdinaryMatrixAction16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ContDiff Interval
namespace EAC.ResultI.StrictCone.Newton16
open Weighted15 Weighted15.Fan
variable {p n:ℕ}
abbrev TestAction (p:ℕ):=Fin p→Fin p→(Vec p→ℂ)→ℂ
structure EntryMeans (U:Ultrafilter ℕ)(V:Set (Vec p))(π:Vec p→Vec 3)(F:ℝ→FourField p)(A:TestAction p):Prop where
  integ : ∀i j h,Continuous h→HasCompactSupport h→∀a b,IntervalIntegrable (fun s=>fourEntry V π (F (Real.exp (-s))) i j h) volume a b
  lim : ∀i j h,Continuous h→HasCompactSupport h→Tendsto (fun k:ℕ=>complexMean (fun s=>fourEntry V π (F (Real.exp (-s))) i j h) ((k:ℝ)+1)) U (𝓝 (A i j h))
def matrixHessian (A:TestAction p)(h f:Vec p→ℂ):ℂ:=
  ∑j,∑i,A i j (fun y=>leviCoeff i j f y*h y)
theorem complexMean_sum {I:Type*}[Fintype I](g:I→ℝ→ℂ)(T:ℝ)(int:∀i,IntervalIntegrable (g i) volume 0 T):
    complexMean (fun u=>∑i,g i u) T=∑i,complexMean (g i) T:=by
  simp only [complexMean,intervalIntegral.integral_finsetSum (fun i _=>int i),Finset.smul_sum]
theorem complexMean_mul (a:ℂ)(f:ℝ→ℂ)(T:ℝ):
    complexMean (fun t=>a*f t) T=a*complexMean f T:=by
  simp only [complexMean,intervalIntegral.integral_const_mul,Complex.real_smul];ring
theorem EntryMeans.hessian {U:Ultrafilter ℕ}{V:Set (Vec p)}{π:Vec p→Vec 3}{F:ℝ→FourField p}{A:TestAction p}
    (R:EntryMeans U V π F A)(h f:Vec p→ℂ)(hc:Continuous h)(fs:Smooth f)(fc:HasCompactSupport f):
    Tendsto (fun k:ℕ=>complexMean (fun u=>fourHessian V π (F (Real.exp (-u))) h f) ((k:ℝ)+1)) U (𝓝 (matrixHessian A h f)):=by
  let g:=fun i j (y:Vec p)=>leviCoeff i j f y*h y
  have cg i j:Continuous (g i j):=(leviCoeff_smooth i j fs).continuous.mul hc
  have sg i j:HasCompactSupport (g i j):=(leviCoeff_compact i j fc).mul_right
  let T:=fun i j s=>fourEntry V π (F (Real.exp (-s))) i j (g i j)
  have it i j a b:IntervalIntegrable (T i j) volume a b:=R.integ i j _ (cg i j) (sg i j) a b
  have lim:=tendsto_finsetSum Finset.univ (fun j _=>tendsto_finsetSum Finset.univ (fun i _=>R.lim i j _ (cg i j) (sg i j)))
  apply lim.congr;intro k;simp only [fourEntry_hessian]
  change (∑j,∑i,complexMean (T i j) _)=complexMean (fun s=>∑j,∑i,T i j s) _
  rw [complexMean_sum _ _ (fun j=>by convert (IntervalIntegrable.sum Finset.univ (fun i _=>it i j 0 ((k:ℝ)+1))) using 1;funext x;simp only [Finset.sum_apply])];apply Finset.sum_congr rfl
  intro j _;exact (complexMean_sum _ _ (fun i=>it i j ..)).symm
theorem EntryMeans.smooth_wall {U:Ultrafilter ℕ}{V:Set (Vec (n+1))}{π:Vec (n+1)→Vec 3}{F:ℝ→FourField (n+1)}{A:TestAction (n+1)}
    (R:EntryMeans U V π F A)(pr:ClosedPrime V)(up:¬AtLeast V id 4)(cl:CycleClosed V π)(bc:∀ε>0,BiClosed (F ε))
    (f:Vec (n+1)→ℂ)(fs:Smooth f)(fc:HasCompactSupport f){q:ℝ}(qp:0<q):
    matrixHessian A (absWall q) f=(1/2:ℂ)*A 0 0 (fun y=>(thinKernel absKernel q (timeIm y):ℂ)*f y):=by
  let g:=fun y:Vec (n+1)=>(thinKernel absKernel q (timeIm y):ℂ)*f y
  have cc:Continuous g:=(Complex.continuous_ofReal.comp ((continuous_const.mul (absKernel_smooth.continuous.comp (continuous_id.div_const _))).comp timeIm.continuous)).mul fs.continuous
  have z:=(R.lim 0 0 g cc fc.mul_left).const_mul (1/2:ℂ)
  apply tendsto_nhds_unique (R.hessian (absWall q) f (absWall_smooth q).continuous fs fc)
  apply z.congr;intro k;rw [←complexMean_mul];apply congrArg (fun h=>complexMean h _);funext t
  exact (four_abs_identity pr up cl (bc _ (Real.exp_pos _)) f fs fc qp).symm
theorem EntryMeans.abs_zero {U:Ultrafilter ℕ}{V:Set (Vec (n+1))}{π:Vec (n+1)→Vec 3}{F:ℝ→FourField (n+1)}{A:TestAction (n+1)}
    (R:EntryMeans U V π F A)(late:(U:Filter ℕ)≤atTop)
    (f:Vec (n+1)→ℂ)(fs:Smooth f)(fc:HasCompactSupport f)(z:Tendsto (fun ε=>fourHessian V π (F ε) timeAbs f) (𝓝[>]0) (𝓝 0)):
    matrixHessian A timeAbs f=0:=
  tendsto_nhds_unique (R.hessian timeAbs f timeAbs_cont fs fc) (logWidth_zero z U late)
end EAC.ResultI.StrictCone.Newton16
end
