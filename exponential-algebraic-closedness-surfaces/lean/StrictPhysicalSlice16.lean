module
public import StrictSpatialRotation16
public import StrictArbitraryGram16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ContDiff ComplexConjugate
namespace EAC.ResultI.StrictCone.Newton16
open Weighted15 Weighted15.Fan EAC.Tropical Toric16.General16 Ordinary16 Density
variable {n d e:ℕ} {W:Set (Point n)}{L:Layout W d}
def timeShear (v:WeightCone n):Branch (n+1) n:=LinearMap.pi (fun k=>LinearMap.proj k.succ+v k • LinearMap.proj 0)
theorem shear_time (v:WeightCone n)(t:ℝ)(x:Vec n):
   timeShear v (imRead (n+1) (timePair (t:ℂ) x))=imRead n x:=by
  funext k;change (x k).im+v k*(t:ℂ).im=(x k).im;simp
theorem shear_axis (v:WeightCone n)(i:Fin n):column (timeShear v) i.succ=column LinearMap.id i:=by
  ext k;change (Pi.single i.succ 1:WeightCone (n+1)) k.succ+v k*(Pi.single i.succ 1:WeightCone (n+1)) 0=(Pi.single i 1:WeightCone n) k
  by_cases z:k=i <;>simp [Pi.single_apply,z]
def Catalogue.spaceF (C:Catalogue L)(A:Rows 2 n)(ε:ℝ)(r:Vec n→Rate n):FourField n:=fun k a l b x=>
  C.smoothHard (rowMap (A 0)) (rowMap (A 1)) (column LinearMap.id l) (column LinearMap.id b)
      (column LinearMap.id k) (column LinearMap.id a) ε (r x)
private theorem smooth_sym (C:Catalogue L)(m:Model W e)(l₀ l₁:Cut n)(U V X Y:Rate n){ε:ℝ}(ep:0<ε)(z:Rate n):
    C.smoothHard l₀ l₁ U V X Y ε z=C.smoothHard l₀ l₁ X Y U V ε z:=by
  rw [C.smoothHard_eq m _ _ _ _ _ _ ep,C.smoothHard_eq m _ _ _ _ _ _ ep]
  apply Finset.sum_congr rfl;intro i _;unfold pieceBlade;ring
/-- The true imaginary shear freezes at EVERY real time, and the quarter-turn
of the original complex cone transfers its trace to the actual real sign strip. -/
theorem Catalogue.room_undisplaced {W':Set (Point (n+1))}{L':Layout W' d}{S:Set (Vec (n+1))}(C:Catalogue L')(m:Model W' e)
    (cone:∀x∈S,∀c:ℂ,c≠0→c • x∈S)(π:Vec (n+1)→L[ℂ]Vec 2)(A:Rows 2 (n+1))(v:Rate (n+1))
    (f:Vec ((n+1)+1)→ℂ){ε:ℝ}(ep:0<ε)(t:ℝ):
    roomFour S π (ordinaryFour C (rowMap (A 0)) (rowMap (A 1)) (nrKernel ε) (fullKernel (n+1) ε) (timeShear v)) f (t:ℂ)=
    spatialAction S π (f∘timePair (t:ℂ)∘quarter (n+1)) (C.spaceF A ε realVector):=by
  rw [room_spatial];unfold spatialAction
  refine Finset.sum_congr rfl fun b _=>Finset.sum_congr rfl fun l _=>Finset.sum_congr rfl fun a _=>Finset.sum_congr rfl fun k _=>?_
  rw [rotated_minor cone π k a l b]
  apply congrArg (cycleCoeff S π _ _);funext x
  change f (timePair _ (quarter (n+1) x))*((mollified C _ _ _ _ _ _ _ _ ((timeShear v) (imRead _ (timePair (t:ℂ) (quarter (n+1) x)))):ℝ):ℂ)=_
  rw [shear_time,quarter_im,←C.smoothHard_eq_mollified _ _ _ _ _ _ ep]
  simp only [shear_axis,Function.comp_apply,Catalogue.spaceF]
  rw [smooth_sym C m _ _ _ _ _ _ ep]
end EAC.ResultI.StrictCone.Newton16
end
