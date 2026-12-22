module
public import StrictOrdinaryVanish16
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory Module
open scoped Classical ENNReal
namespace EAC.ResultI.StrictCone.Newton16
open Ordinary16 Weighted15
variable {n:ℕ} {X:Set (Vec n)} {π:Vec n→Vec 2}
theorem postcompose_square (T:Vec 2→L[ℂ]Vec 2) {f:Vec 2→Vec 2}{z:Vec 2}(an:DifferentiableAt ℂ f z):
    detDensity (T∘f) z^2=ENNReal.ofReal ‖T.det‖^2*detDensity f z^2:=by
  have eq:fderiv ℂ (T ∘ f) z=T.comp (fderiv ℂ f z):=(T.hasFDerivAt.comp _ an.hasFDerivAt).fderiv
  rw [detDensity, eq]; change ENNReal.ofReal ‖LinearMap.det (T.toLinearMap.comp (fderiv ℂ f z).toLinearMap)‖^2=_
  rw [LinearMap.det_comp,norm_mul,ENNReal.ofReal_mul (norm_nonneg _),mul_pow];rfl

theorem bank_changed_frame {A:Rows 2 n}(B:TraceBank X π)(T:Vec 2→L[ℂ]Vec 2)(K:Set (Vec n))(km:MeasurableSet K):
    B.graphMeasure (fun χ u=>detDensity (T∘addMap A∘χ) u^2) K=ENNReal.ofReal ‖T.det‖^2*jacMeasure B A K:=by
  rw [B.graphMeasure_apply _ _ km,jacMeasure,B.graphMeasure_apply _ _ km,←ENNReal.tsum_mul_left]
  apply tsum_congr;intro i
  rw [←lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
  apply setLIntegral_congr_fun (B.piece_meas km i)
  intro x sx
  have an:=((B.charts i.1 x (B.sub _ sx.1)).1 i.2).differentiableAt
  have dif:DifferentiableAt ℂ (addMap A∘B.g i.1 i.2) x:=by
    have eq:((integralRows A).toContinuousLinearMap ∘ B.g i.1 i.2)=addMap A∘B.g i.1 i.2:=funext fun z=>integralRows_apply .. 
    exact eq ▸ (((integralRows A).toContinuousLinearMap.differentiableAt).comp x an)
  exact postcompose_square T dif
end EAC.ResultI.StrictCone.Newton16
end
