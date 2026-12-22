module
public import OrdinaryReadField16
public import StrictSmoothFormSplit16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module MeasureTheory
open scoped Classical ContDiff Convolution
namespace EAC.ResultI.StrictCone.Newton16
open Toric16.General16 Density EAC.Tropical
variable {n d e:ℕ} {W:Set (Point n)} {L:Layout W d}
def nrKernel (ε:ℝ)(y:ℝ×ℝ):ℝ:=normal.f (ε⁻¹ • y)/ε^2
def fullKernel (n:ℕ)(ε:ℝ)(y:WeightCone n):ℝ:=(ε^n)⁻¹ * (standard n).f (ε⁻¹ • y)
theorem nrKernel_smooth (ε:ℝ):ContDiff ℝ ∞ (nrKernel ε):=by
  have h:ContDiff ℝ ∞ (fun y:ℝ×ℝ=>ε⁻¹ • y):=(ε⁻¹ • (ContinuousLinearMap.id ℝ _)).contDiff
  exact (normal.smooth.comp h).div_const _
theorem fullKernel_smooth (n:ℕ)(ε:ℝ):ContDiff ℝ ∞ (fullKernel n ε):=
  by
    have h:ContDiff ℝ ∞ (fun y:WeightCone n=>ε⁻¹ • y):=(ε⁻¹ • (ContinuousLinearMap.id ℝ _)).contDiff
    exact contDiff_const.mul ((standard n).smooth.comp h)
theorem fullKernel_compact (n:ℕ){ε:ℝ}(ep:0<ε):HasCompactSupport (fullKernel n ε):=by
  let H:WeightCone n≃ₜWeightCone n:=Homeomorph.smulOfNeZero (ε⁻¹) (inv_ne_zero ep.ne')
  exact (HasCompactSupport.comp_homeomorph (standard n).compact H).mul_left
theorem Catalogue.smoothHard_eq_mollified (C:Catalogue L)(l₀ l₁:Cut n)(X Y U V:WeightCone n){ε:ℝ}(ep:0<ε):
    C.smoothHard l₀ l₁ X Y U V ε=mollified C l₀ l₁ (nrKernel ε) (fullKernel n ε) X Y U V:=by
  funext z;let f:=hard C l₀ l₁ (nrKernel ε) X Y U V
  let G:=fun v:WeightCone n=>(standard n).f (ε⁻¹ • v)*f (z-v)
  have scale:=Measure.integral_comp_smul_of_nonneg volume G ε (hR:=ep.le)
  simp only [G,smul_smul,inv_mul_cancel₀ ep.ne',one_smul,Module.finrank_pi,Fintype.card_fin,smul_eq_mul] at scale
  change (∫u,(standard n).f u*f (z-ε • u))=∫x,f x*fullKernel n ε (z-x)
  rw [scale,←integral_const_mul]
  let J:=fun x:WeightCone n=>f x*fullKernel n ε (z-x)
  change _=∫x,J x
  rw [←integral_sub_left_eq_self J volume z];apply integral_congr_ae;filter_upwards with v
  dsimp only [J,fullKernel];rw [sub_sub_cancel];ring
theorem Catalogue.blade_split {L:Layout W d}(C:Catalogue L)(m:Model W e)(l₀ l₁:Cut n)(X Y U V:WeightCone n){ε:ℝ}(ep:0<ε)(z:WeightCone n):
    mollified C l₀ l₁ (nrKernel ε) (fullKernel n ε) X Y U V z=
    ∑i:Occupied C.occ,C.coefficient i (quotientMap L.frame i.val.2.val l₀ l₁) ε z*
       (stripBlade L.frame i.val.2.val l₀ l₁ X Y*stripBlade L.frame i.val.2.val l₀ l₁ U V):=by
  rw [←C.smoothHard_eq_mollified l₀ l₁ X Y U V ep];exact C.smoothHard_eq m l₀ l₁ X Y U V ep z
end EAC.ResultI.StrictCone.Newton16
end
