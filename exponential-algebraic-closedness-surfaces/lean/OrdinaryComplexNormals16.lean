module
public import OrdinaryCommonNormals16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module Matrix
open scoped Classical
namespace EAC.ResultI.StrictCone.Newton16
open Ordinary16 Toric16.General16 Normal14
variable {p d n m:ℕ} {W:Set (Point n)}
def cx (T:Branch n m):Vec n→L[ℂ]Vec m:=
  (Matrix.toLin' ((LinearMap.toMatrix' T).map Complex.ofReal)).toContinuousLinearMap
theorem re_cx (T:Branch n m)(x:Vec n):realVector (cx T x)=T (realVector x):=by
  rw [←LinearMap.toMatrix'_mulVec T]
  funext i
  change ((∑j,((LinearMap.toMatrix' T i j:ℝ):ℂ)*x j).re)=∑j,LinearMap.toMatrix' T i j*(x j).re
  simp [Complex.mul_re]
theorem cx_lift (T:Branch n m)(u:WeightCone n):cx T (liftWeight u)=liftWeight (T u):=by
  rw [←LinearMap.toMatrix'_mulVec T u]
  funext i
  change (∑j,((LinearMap.toMatrix' T i j:ℝ):ℂ)*(u j:ℂ))=((∑j,LinearMap.toMatrix' T i j*(u j)):ℝ)
  push_cast;rfl
theorem cx_unique (F G:Vec n→L[ℂ]Vec m)
    (eq:∀u:WeightCone n,F (liftWeight u)=G (liftWeight u)):F=G:=by
  apply ContinuousLinearMap.coe_injective;apply LinearMap.toMatrix'.injective
  ext i j;change F (Pi.single j 1) i=G (Pi.single j 1) i
  have h:liftWeight (Pi.single j (1:ℝ))=Pi.single j (1:ℂ):=by
    funext k;by_cases a:k=j <;> simp [liftWeight,Pi.single_apply,a]
  simpa [h] using congrFun (eq (Pi.single j 1)) i
theorem cx_comp (T:Branch n m)(S:Branch p n):cx (T.comp S)=(cx T).comp (cx S):=by
  apply cx_unique;intro u;change cx _ (liftWeight u)=cx T (cx S (liftWeight u));rw [cx_lift,cx_lift,cx_lift];rfl
theorem cx_rows (A:Rows m n):cx (realRows A)=(integralRows A).toContinuousLinearMap:=by
  apply cx_unique;intro u;rw [cx_lift];exact (rows_lift A u).symm
theorem complex_factor_projected (L:Layout W d)(A:Rows 2 n){k:Branch d n}(kf:k∈L.jets)(kp:k.range=(realRows A).ker)
    {j:Branch d n}(jf:j∈L.jets):∃N:Rows 2 n, Indep N ∧ j.range=(realRows N).ker ∧
    ∃T:Vec 2→L[ℂ]Vec 2, cx (projected A L.frame j)=T.comp (integralRows N).toContinuousLinearMap:=by
  obtain ⟨N,ni,p,T,_,eq⟩:=factor_projected L A kf kp jf
  exact ⟨N,ni,p,cx T,by rw [eq,cx_comp,cx_rows]⟩
end EAC.ResultI.StrictCone.Newton16
end
