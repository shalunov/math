module
public import StrictOrdinaryCovariance16
public import WeightedCylinderFrame15
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory Module
open scoped Classical ENNReal
namespace EAC.ResultI.StrictCone.Newton16
open EAC.Tropical Weighted15 Density Cone
variable {n d N e:ℕ} {W:Set (Point n)} {L:Layout W d}

def cylinderLinear (π:Vec n→L[ℂ]Vec e):Vec (n+1)→L[ℂ]Vec (e+1):=
  ContinuousLinearMap.pi (Fin.cons (ContinuousLinearMap.proj 0) (fun j=>(ContinuousLinearMap.proj j).comp (π.comp (ContinuousLinearMap.pi (fun i=>ContinuousLinearMap.proj i.succ)))))
theorem cylinderLinear_apply (π:Vec n→L[ℂ]Vec e)(z:Vec (n+1)):cylinderLinear π z=cylProjection π z:=by
  funext i;refine Fin.cases rfl (fun j=>rfl) i

def displacedLinear (v:Vec n):Vec (n+1)→L[ℂ]Vec n:=
  ContinuousLinearMap.pi (fun j=>ContinuousLinearMap.proj j.succ+(v j) • ContinuousLinearMap.proj 0)
theorem displacedLinear_at (v z:Vec n)(t:ℂ):displacedLinear v (timePair t z)=z+t • v:=by
  ext j;change z j+v j*t= z j+t*v j;rw [mul_comm]

def Catalogue.component {S:Set (Vec N)}{π:Vec N→L[ℂ]Vec e}(C:Catalogue L)(B:TraceBank S π)
    (Q:Occupied C.occ→Rate n→L[ℝ]ℝ×ℝ)(H:Vec N→L[ℂ]Vec n)(P:Occupied C.occ→Vec N→L[ℂ]Vec e)(ε:ℝ):Measure (Vec N):=
  ∑i:Occupied C.occ,B.graphMeasure (C.cylinderDensity i (Q i) H (P i) ε)

theorem Catalogue.component_dilate {S:Set (Vec N)}{π:Vec N→L[ℂ]Vec e}(C:Catalogue L)(B:TraceBank S π)
    (Q:Occupied C.occ→Rate n→L[ℝ]ℝ×ℝ)(H:Vec N→L[ℂ]Vec n)(P:Occupied C.occ→Vec N→L[ℂ]Vec e)(ε a:ℝ)(ap:0<a)
    (cone:∀q:ℂ,q≠0→∀x∈S,q • x∈S):
    C.component B Q H P (a*ε)=ENNReal.ofReal (a^(2*e)/a^2) • (C.component B Q H P ε).map (fun x=>(a:ℂ) • x):=by
  have cm:Continuous (fun x:Vec N=>(a:ℂ) • x):=continuous_id.const_smul (a:ℂ)
  unfold component;rw [Measure.map_finset_sum' cm.aemeasurable,Finset.smul_sum];apply Finset.sum_congr rfl
  intro i _;exact C.cylinder_measure_dilate i _ _ _ _ _ ap _ cone

theorem Catalogue.test_dilate {S:Set (Vec N)}{π:Vec N→L[ℂ]Vec e}(C:Catalogue L)(B:TraceBank S π)
    (Q:Occupied C.occ→Rate n→L[ℝ]ℝ×ℝ)(H:Vec N→L[ℂ]Vec n)(P:Occupied C.occ→Vec N→L[ℂ]Vec e)(ε a:ℝ)(ap:0<a)
    (cone:∀q:ℂ,q≠0→∀x∈S,q • x∈S){E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E](f:Vec N→E)(fc:Continuous f):
    (∫x,f x ∂C.component B Q H P (a*ε))=(a^(2*e)/a^2) • (∫x,f ((a:ℂ) • x) ∂C.component B Q H P ε):=by
  have cm:Continuous (fun x:Vec N=>(a:ℂ) • x):=continuous_id.const_smul (a:ℂ)
  rw [C.component_dilate B Q H P ε a ap cone,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),integral_map cm.aemeasurable fc.aestronglyMeasurable]

/-- The scalar coefficient of each polarized current measure on the genuine
three-complex-dimensional displaced cylinder has mass exponent FOUR, hence
the current pullback has degree TWO after scaling a test two-form. -/
theorem Catalogue.displaced_test_dilate {X:Set (Vec n)}(cone:∀x∈X,∀q:ℂ,q≠0→q • x∈X)
    (C:Catalogue L)(A:Rows 2 n)
    (B:TraceBank (cylinder X) (cylinderLinear (integralRows A).toContinuousLinearMap))
    (Q:Occupied C.occ→Rate n→L[ℝ]ℝ×ℝ)(v:Vec n)(P:Occupied C.occ→Vec (n+1)→L[ℂ]Vec 3)
    (ε a:ℝ)(ap:0<a){E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E](f:Vec (n+1)→E)(fc:Continuous f):
    (∫x,f x ∂C.component B Q (displacedLinear v) P (a*ε))=a^4 • (∫x,f ((a:ℂ) • x) ∂C.component B Q (displacedLinear v) P ε):=by
  have con:∀q:ℂ,q≠0→∀x∈cylinder X,q • x∈cylinder X:=fun q nz x hx=>cone (tailVec x) hx q nz
  rw [C.test_dilate B Q (displacedLinear v) P ε a ap con f fc]
  congr 1;change a^6/a^2=a^4;field_simp
end EAC.ResultI.StrictCone.Newton16
end
