module
public import OrdinaryKernelJoin16
public import OrdinaryComplexNormals16
public import OrdinaryBladeDet16
public import OrdinaryPhysicalLimit16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module MeasureTheory MvPolynomial
open scoped Classical ENNReal ComplexConjugate
namespace EAC.ResultI.StrictCone.Newton16
open EAC.Tropical Ordinary16 Toric16.General16 Normal14 Weighted15 Density
variable {n p d e:ℕ} {W:Set (Point n)} {L:Layout W d}
theorem im_cx (T:Branch p n)(x:Vec p):imRead n (cx T x)=T (imRead p x):=by
  rw [←LinearMap.toMatrix'_mulVec T]
  funext i
  change ((∑j,((LinearMap.toMatrix' T i j:ℝ):ℂ)*x j).im)=∑j,LinearMap.toMatrix' T i j*(x j).im
  simp [Complex.mul_im]
def phase (R:Branch p n):Vec p→L[ℂ]Vec n:=(-Complex.I) • cx R
theorem phase_re (R:Branch p n)(x:Vec p):realVector (phase R x)=R (imRead p x):=by
  rw [←im_cx];ext i;change (-Complex.I*(cx R x i)).re=(cx R x i).im;simp [Complex.mul_re]
def normalRow (T:Branch p 2)(i:Fin 2):Vec p→L[ℂ]ℂ:=(ContinuousLinearMap.proj i).comp (cx T)
theorem lift_axis_real (k:Fin p):liftWeight (Pi.single k (1:ℝ))=StrictCone.axis k:=by
  ext i;by_cases eq:i=k <;>simp [StrictCone.axis,liftWeight,Pi.single_apply,eq]
theorem normal_axis (T:Branch p 2)(i:Fin 2)(k:Fin p):normalRow T i (StrictCone.axis k)=((T (Pi.single k 1) i:ℝ):ℂ):=by
  rw [←lift_axis_real];change (cx T (liftWeight _)) i=_;rw [cx_lift];rfl
theorem blade_axis (A:Rows 2 n)(B:Rows d n)(j:Branch d n)(R:Branch p n)(i k:Fin p):
    complexBlade (normalRow ((projected A B j).comp R) 0) (normalRow ((projected A B j).comp R) 1) i k=
    (stripBlade B j (rowMap (A 0)) (rowMap (A 1)) (column R i) (column R k):ℝ):=by
  simp only [complexBlade,normal_axis,stripBlade_eq,read_quotient,detPair]
  push_cast;simp only [LinearMap.comp_apply,Function.comp_apply,column];ring
def frameThree (T:Branch p 2)(a:Vec p→L[ℂ]ℂ):Vec p→L[ℂ]Vec 3:=
  ContinuousLinearMap.pi (Fin.cons a (fun i=>normalRow T i))
theorem frame_normal (R:Branch p n)(A:Rows 2 n)(C:Catalogue L)(i:Occupied C.occ)(a:Vec p→L[ℂ]ℂ)(x:Vec p):
    let P:=frameThree ((projected A L.frame i.val.2.val).comp R) a
    ((P x 1).im,(P x 2).im)=commonQ C A i (realVector (phase R x)):=by
  intro P;rw [phase_re,commonQ,read_quotient]
  let T:=(projected A L.frame i.val.2.val).comp R
  change (imRead 2 (cx T x) 0,imRead 2 (cx T x) 1)=_
  rw [im_cx];rfl
end EAC.ResultI.StrictCone.Newton16
end
