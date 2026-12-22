module
public import OrdinaryTestedJump16
public import OrdinaryHardForm16
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module MeasureTheory
open scoped Classical
namespace EAC.ResultI.StrictCone.Newton16
open Toric16.General16
variable {d a n e:ℕ} {W:Set (Point (a+1))}
theorem door_c1 (b:Bool):ContDiff ℝ 1 (door b):=by
  cases b
  · change ContDiff ℝ 1 (fun x:ℝ=>1-Real.smoothTransition x)
    exact contDiff_const.sub Real.smoothTransition.contDiff
  exact Real.smoothTransition.contDiff
theorem mixture_c1 {L:Layout W d}(D:Catalogue L)(l₀ l₁:Cut (a+1))(τ:(ℝ×ℝ)→ℝ)(sf:ContDiff ℝ 1 τ)(X Y A B:WeightCone (a+1))(ε:ℝ):ContDiff ℝ 1 (mixture D l₀ l₁ τ ε X Y A B):=by
  apply ContDiff.sum;intro s hs
  apply ContDiff.mul
  · apply contDiff_prod;intro i hi
    exact (door_c1 (s i)).comp (((i.val.comp (realRows L.frame)).toContinuousLinearMap.contDiff).div_const _)
  apply ContDiff.sum;intro j hj
  exact contDiff_const.mul (sf.comp (quotientMap L.frame j l₀ l₁).contDiff)

theorem tested_curl {L:Layout W d}(D:Catalogue L)(m:Model W e)(ih:Fin d)(simple:Set.InjOn (fun f:Cut d=>f.ker) D.walls)
    (l₀ l₁:Cut (a+1))(τ:(ℝ×ℝ)→ℝ)(sf:Differentiable ℝ τ)(X Y A B C:WeightCone (a+1))
    (Ψ:WeightCone (a+1)→ℝ)(pc:Continuous Ψ)(ks:HasCompactSupport Ψ)(ε:ℕ→ℝ)(pos:∀k,0<ε k)(sm:Tendsto ε atTop (𝓝 0)):
    Tendsto (fun k=>∫x,Ψ x*(fderiv ℝ (mixture D l₀ l₁ τ (ε k) X Y B C) x A-
       fderiv ℝ (mixture D l₀ l₁ τ (ε k) X Y A C) x B+fderiv ℝ (mixture D l₀ l₁ τ (ε k) X Y A B) x C)) atTop (𝓝 0):=by
  let f:=fun i:↥D.walls=>i.val.comp (realRows L.frame)
  let G:=fun (k:ℕ)(i:↥D.walls)(x:WeightCone (a+1))=>(ε k)⁻¹*layerKernel (f i x/ε k)*(Ψ x*jumpLayer D l₀ l₁ τ (ε k) X Y A B C i x)
  have intg(k i):Integrable (G k i):=by
    have ck:Continuous layerKernel:=(Real.smoothTransition.contDiff (n:=2)).continuous_deriv (by simp)
    apply Continuous.integrable_of_hasCompactSupport _ ((ks.mul_right (f':=jumpLayer D l₀ l₁ τ (ε k) X Y A B C i)).mul_left)
    exact (continuous_const.mul (ck.comp ((f i).continuous_of_finiteDimensional.div_const _))).mul (pc.mul (jump_cont D l₀ l₁ τ sf _ _ _ _ _ _ i))
  have eq(k x):Ψ x*(fderiv ℝ (mixture D l₀ l₁ τ (ε k) X Y B C) x A-fderiv ℝ (mixture D l₀ l₁ τ (ε k) X Y A C) x B+fderiv ℝ (mixture D l₀ l₁ τ (ε k) X Y A B) x C)=∑i:↥D.walls,G k i x:=by
    rw [mixture_curl D l₀ l₁ τ sf,Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;dsimp [G,f];ring
  simp_rw [eq,integral_finsetSum _ (fun i _=>intg _ i)]
  simpa only [Finset.sum_const_zero] using (tendsto_finsetSum Finset.univ (fun i _=>tested_jump D m ih simple l₀ l₁ τ sf X Y A B C Ψ pc ks ε pos sm i))

def testDeriv (Ψ:WeightCone n→ℝ)(A:WeightCone n)(x:WeightCone n):ℝ:=fderiv ℝ Ψ x A

theorem parts (Ψ F:WeightCone n→ℝ)(ps:ContDiff ℝ 1 Ψ)(ks:HasCompactSupport Ψ)(fs:ContDiff ℝ 1 F)(A:WeightCone n):
    (∫x,Ψ x* testDeriv F A x)= -(∫x,testDeriv Ψ A x*F x):=by
  have cc (g:WeightCone n→ℝ)(h:ContDiff ℝ 1 g):Continuous (testDeriv g A):=(h.continuous_fderiv one_ne_zero).clm_apply continuous_const
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (( (cc Ψ ps).mul fs.continuous).integrable_of_hasCompactSupport (ks.fderiv_apply (𝕜:=ℝ) A).mul_right)
       ((ps.continuous.mul (cc F fs)).integrable_of_hasCompactSupport ks.mul_right)
       ((ps.continuous.mul fs.continuous).integrable_of_hasCompactSupport ks.mul_right)
       (fun z _=>ps.differentiable (by simp) z) (fun z _=>fs.differentiable (by simp) z)

/-- Distributional closedness of the actual positive weighted ordinary
graph cycle, transversely thickened at arbitrary width. No cell Stokes
or tropical-current assumption is needed. -/
theorem weak_closed {L:Layout W d}(D:Catalogue L)(m:Model W e)(ih:Fin d)(simple:Set.InjOn (fun f:Cut d=>f.ker) D.walls)
    (l₀ l₁:Cut (a+1))(τ:(ℝ×ℝ)→ℝ)(sf:ContDiff ℝ 1 τ)(X Y A B C:WeightCone (a+1))
    (Ψ:WeightCone (a+1)→ℝ)(ps:ContDiff ℝ 1 Ψ)(ks:HasCompactSupport Ψ):
    (∫x,testDeriv Ψ A x*hard D l₀ l₁ τ X Y B C x)-
    (∫x,testDeriv Ψ B x*hard D l₀ l₁ τ X Y A C x)+
    (∫x,testDeriv Ψ C x*hard D l₀ l₁ τ X Y A B x)=0:=by
  let ε:=fun k:ℕ=>1/((k:ℝ)+1)
  have ep(k):0<ε k:=by dsimp [ε];positivity
  have sm:Tendsto ε atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  let F:=fun k U V=>mixture D l₀ l₁ τ (ε k) X Y U V
  have smooth(k U V):ContDiff ℝ 1 (F k U V):=mixture_c1 D _ _ _ sf _ _ _ _ _
  have intg(k U V T):Integrable (fun x=>Ψ x*testDeriv (F k U V) T x):=(ps.continuous.mul (((smooth k U V).continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport ks.mul_right
  have pieces(k): (∫x,Ψ x*(testDeriv (F k B C) A x-testDeriv (F k A C) B x+testDeriv (F k A B) C x)) =
       -((∫x,testDeriv Ψ A x*F k B C x)-(∫x,testDeriv Ψ B x*F k A C x)+(∫x,testDeriv Ψ C x*F k A B x)):=by
    have isub:Integrable (fun x=>Ψ x*testDeriv (F k B C) A x-Ψ x*testDeriv (F k A C) B x):=(intg k B C A).sub (intg k A C B)
    simp_rw [mul_add,mul_sub];rw [integral_add isub (intg k A B C),integral_sub (intg k B C A) (intg k A C B),parts Ψ _ ps ks (smooth ..),parts Ψ _ ps ks (smooth ..),parts Ψ _ ps ks (smooth ..)];ring
  have approx:=tested_curl D m ih simple l₀ l₁ τ (sf.differentiable (by simp)) X Y A B C Ψ ps.continuous ks ε ep sm
  change Tendsto (fun k=>∫x,Ψ x*(testDeriv (F k B C) A x-testDeriv (F k A C) B x+testDeriv (F k A B) C x)) _ _ at approx
  simp_rw [pieces] at approx
  have lim(T U V):Tendsto (fun k=>∫x,testDeriv Ψ T x*F k U V x) atTop (𝓝 (∫x,testDeriv Ψ T x*hard D l₀ l₁ τ X Y U V x)):=
     mixture_test D m l₀ l₁ τ (sf.differentiable (by simp)) X Y U V _ ((ps.continuous_fderiv one_ne_zero).clm_apply continuous_const) (ks.fderiv_apply (𝕜:=ℝ) T) ε ep sm
  exact neg_eq_zero.mp (tendsto_nhds_unique ((((lim A B C).sub (lim B A C)).add (lim C A B)).neg) approx)
end EAC.ResultI.StrictCone.Newton16
end
