module
public import OrdinaryWeakClosed16
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module MeasureTheory
open scoped Classical Convolution ContDiff
namespace EAC.ResultI.StrictCone.Newton16
open Toric16.General16
variable {a n d e:ℕ} {W:Set (Point n)}
theorem hard_locallyIntegrable {L:Layout W d}(D:Catalogue L)(m:Model W e)(l₀ l₁:Cut n)(τ:(ℝ×ℝ)→ℝ)
    (sf:Differentiable ℝ τ)(X Y A B:WeightCone n):LocallyIntegrable (hard D l₀ l₁ τ X Y A B) volume:=by
  let ε:=fun k:ℕ=>1/((k:ℝ)+1)
  have ep(k):0<ε k:=by dsimp [ε];positivity
  have hs:=mixture_ae D m l₀ l₁ τ X Y A B ε ep tendsto_one_div_add_atTop_nhds_zero_nat
  have meas:AEStronglyMeasurable (hard D l₀ l₁ τ X Y A B) volume:=aestronglyMeasurable_of_tendsto_ae atTop
    (fun k=>(mixture_cont D l₀ l₁ τ sf X Y A B (ε k)).aestronglyMeasurable)
    (hs.mono fun x yes=>tendsto_const_nhds.congr' (yes.mono fun _ k=>k.symm))
  let G:=fun x:WeightCone n=>∑s:Code D.walls,|transverse L (D.mass s) l₀ l₁ τ X Y A B x|
  have c:Continuous G:=continuous_finsetSum _ (fun s _=>(transverse_diff L _ _ _ τ sf _ _ _ _).continuous.abs)
  apply c.locallyIntegrable.mono meas (ae_of_all _ fun x=>?_);rw [Real.norm_eq_abs,Real.norm_eq_abs]
  apply le_trans _ (le_abs_self _)
  exact Finset.single_le_sum (fun s _=>abs_nonneg (transverse L (D.mass s) l₀ l₁ τ X Y A B x)) (Finset.mem_univ (label D.walls (realRows L.frame x)))

def mollified {L:Layout W d}(D:Catalogue L)(l₀ l₁:Cut n)(τ:(ℝ×ℝ)→ℝ)(κ:WeightCone n→ℝ)
    (X Y U V:WeightCone n):WeightCone n→ℝ:=
  convolution (hard D l₀ l₁ τ X Y U V) κ (ContinuousLinearMap.mul ℝ ℝ) volume

theorem mollified_smooth {L:Layout W d}(D:Catalogue L)(m:Model W e)(l₀ l₁:Cut n)(τ:(ℝ×ℝ)→ℝ)
    (sf:Differentiable ℝ τ)(κ:WeightCone n→ℝ)(ks:HasCompactSupport κ)(cs:ContDiff ℝ ∞ κ)(X Y U V:WeightCone n):
    ContDiff ℝ ∞ (mollified D l₀ l₁ τ κ X Y U V):=
  ks.contDiff_convolution_right _ (hard_locallyIntegrable D m l₀ l₁ τ sf X Y U V) cs

theorem mollified_deriv {L:Layout W d}(D:Catalogue L)(m:Model W e)(l₀ l₁:Cut n)(τ:(ℝ×ℝ)→ℝ)
    (sf:Differentiable ℝ τ)(κ:WeightCone n→ℝ)(ks:HasCompactSupport κ)(cs:ContDiff ℝ 1 κ)(X Y U V x T:WeightCone n):
    testDeriv (mollified D l₀ l₁ τ κ X Y U V) T x = ∫z,hard D l₀ l₁ τ X Y U V z * testDeriv κ T (x-z):=by
  let M:=ContinuousLinearMap.mul ℝ ℝ
  have loc:=hard_locallyIntegrable D m l₀ l₁ τ sf X Y U V
  have h:=ks.hasFDerivAt_convolution_right M loc cs x
  change fderiv ℝ (convolution _ κ M volume) x T=_
  rw [h.fderiv,convolution_precompR_apply M loc (ks.fderiv ℝ) (cs.continuous_fderiv one_ne_zero)]
  rfl

/-- A smooth closed representative for *ordinary*, arbitrary codimension-two
positive fan counts, not restricted to a product of two tropical walls. -/
theorem mollified_closed {W:Set (Point (a+1))}{L:Layout W d}(D:Catalogue L)(m:Model W e)(ih:Fin d)
    (simple:Set.InjOn (fun f:Cut d=>f.ker) D.walls)(l₀ l₁:Cut (a+1))(τ:(ℝ×ℝ)→ℝ)(sf:ContDiff ℝ 1 τ)
    (κ:WeightCone (a+1)→ℝ)(ks:HasCompactSupport κ)(cs:ContDiff ℝ 1 κ)(X Y A B C x:WeightCone (a+1)):
    testDeriv (mollified D l₀ l₁ τ κ X Y B C) A x-
    testDeriv (mollified D l₀ l₁ τ κ X Y A C) B x+
    testDeriv (mollified D l₀ l₁ τ κ X Y A B) C x=0:=by
  let Ψ:=fun z:WeightCone (a+1)=>κ (x-z)
  have ps:ContDiff ℝ 1 Ψ:=cs.comp (contDiff_const.sub contDiff_id)
  let ref:WeightCone (a+1)≃ₜWeightCone (a+1):=
    {toFun:=fun z=>x-z,invFun:=fun z=>x-z,left_inv:=fun z=>by simp,right_inv:=fun z=>by simp,
     continuous_toFun:=continuous_const.sub continuous_id,continuous_invFun:=continuous_const.sub continuous_id}
  have k:HasCompactSupport Ψ:=ks.comp_homeomorph ref
  have neg(T z):testDeriv Ψ T z= -testDeriv κ T (x-z):=by
    have arg:HasFDerivAt (fun z:WeightCone (a+1)=>x-z) (-(ContinuousLinearMap.id ℝ _)) z:=by simpa using (hasFDerivAt_id (𝕜:=ℝ) z).const_sub x
    have chain:=((cs.differentiable (by simp) (x-z)).hasFDerivAt.comp z arg).fderiv
    simp [testDeriv,Ψ,show fderiv ℝ Ψ z = (fderiv ℝ κ (x-z)).comp (-(ContinuousLinearMap.id ℝ _)) from chain]
  have accepted:=weak_closed D m ih simple l₀ l₁ τ sf X Y A B C Ψ ps k
  simp_rw [neg,neg_mul,integral_neg] at accepted
  simp only [mollified_deriv D m l₀ l₁ τ (sf.differentiable (by simp)) κ ks cs]
  simp_rw [mul_comm (hard D l₀ l₁ τ _ _ _ _ _) _]
  linarith
end EAC.ResultI.StrictCone.Newton16
end
