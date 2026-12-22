module
public import StrictFastDirectionalGreen16
@[expose] public section
noncomputable section
set_option maxHeartbeats 700000
open Set Filter Topology Metric Function MeasureTheory Real Complex
open scoped Classical ENNReal ComplexConjugate ContDiff
namespace EAC.ResultI.Weighted15.Divisor16.AffineSlice
open Fan StrictCone StrictCone.Freeze15
def vecPair:Plane≃L[ℂ]Vec 2:=
  (show Plane≃ₗ[ℂ]Vec 2 from {
    toFun:=pairVec
    invFun:=fun x=>(x 0,x 1)
    left_inv:=fun x=>rfl
    right_inv:=fun x=>by ext i;fin_cases i <;>rfl
    map_add':=fun x y=>by ext i;fin_cases i <;>rfl
    map_smul':=fun a x=>by ext i;fin_cases i <;>rfl}).toContinuousLinearEquiv
theorem pair_change {T:Type*}[NormedAddCommGroup T][NormedSpace ℝ T](f:Vec 2→T):
    (∫q:Plane,f (pairVec q))=∫x:Vec 2,f x:=by
  let e:Plane≃ᵐVec 2:=(MeasurableEquiv.piFinTwo (fun _:Fin 2=>ℂ)).symm
  have eq:⇑e=pairVec:=by funext q i;fin_cases i <;>rfl
  have mp:MeasurePreserving e volume volume:=(volume_preserving_piFinTwo (fun _:Fin 2=>ℂ)).symm
  rw [←eq];exact mp.integral_comp' f
theorem second_linear {E F:Type*}[NormedAddCommGroup E][NormedSpace ℂ E][NormedSpace ℝ E][IsScalarTower ℝ ℂ E][NormedAddCommGroup F][NormedSpace ℂ F][NormedSpace ℝ F][IsScalarTower ℝ ℂ F]
    (L:E→L[ℂ]F)(h:F→ℝ)(x u v:E)(sm:ContDiffAt ℝ 2 h (L x)):second (h ∘ ⇑L) x u v=second h (L x) (L u) (L v):=by
  let A:=L.restrictScalars ℝ
  have neigh:∀ᶠy in 𝓝 x,DifferentiableAt ℝ h (L y):=by
    filter_upwards [L.continuous.continuousAt (x:=x) (sm.eventually (by decide))] with y dy
    exact (show ContDiffAt ℝ 2 h (L y) from dy).differentiableAt (by decide)
  have local':(fun y=>fderiv ℝ (h ∘ ⇑L) y v)=ᶠ[𝓝 x]fun y=>fderiv ℝ h (L y) (L v):=by
    filter_upwards [neigh] with y dy;exact congrArg (fun D:E→L[ℝ]ℝ=>D v) ((dy.hasFDerivAt.comp y (A.hasFDerivAt)).fderiv)
  have g:DifferentiableAt ℝ (fun y=>fderiv ℝ h y (L v)) (L x):=(sm.fderiv_right (m:=1) (by decide)).differentiableAt one_ne_zero |>.clm_apply (differentiableAt_const _)
  unfold second;rw [local'.fderiv_eq]
  exact congrArg (fun D:E→L[ℝ]ℝ=>D u) ((g.hasFDerivAt.comp x A.hasFDerivAt).fderiv)
theorem levi_linear (h:Vec 2→ℝ)(x u v:Plane)(sm:ContDiffAt ℝ 2 h (pairVec x)):
    levi4 (h∘pairVec) x u v=levi4 h (pairVec x) (pairVec u) (pairVec v):=by
  change levi4 (h∘vecPair.toContinuousLinearMap) x u v=levi4 h (vecPair x) (vecPair u) (vecPair v)
  have eq(u v:Plane):second (h∘vecPair.toContinuousLinearMap) x u v=second h (vecPair x) (vecPair u) (vecPair v):=second_linear vecPair.toContinuousLinearMap h x u v sm
  simp only [levi4,eq,map_smul]
theorem mix_pair {f g:Vec 2→ℝ}(x:Plane)(fs:ContDiffAt ℝ 2 f (pairVec x))(gs:ContDiffAt ℝ 2 g (pairVec x)):
    mixedLevi (f∘pairVec) (g∘pairVec) x a0 a1=Flat16.mix f g (pairVec x):=by
  unfold mixedLevi Flat16.mix
  simp only [mixedLevi,levi_linear _ _ _ _ fs,levi_linear _ _ _ _ gs]
  have e₀:pairVec a0=axis 0:=by ext i;fin_cases i <;>simp [a0,pairVec,axis]
  have e₁:pairVec a1=axis 1:=by ext i;fin_cases i <;>simp [a1,pairVec,axis]
  rw [e₀,e₁]
end EAC.ResultI.Weighted15.Divisor16.AffineSlice
end




