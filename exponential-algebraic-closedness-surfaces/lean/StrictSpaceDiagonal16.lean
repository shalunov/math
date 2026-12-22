module
public import StrictPhysicalSlice16
public import StrictOrdinaryCovariance16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ENNReal ComplexConjugate
namespace EAC.ResultI.StrictCone.Newton16
open Weighted15 Weighted15.Fan EAC.Tropical Toric16.General16 Ordinary16 Normal14 Density
variable {n d e:ℕ} {W:Set (Point n)}{L:Layout W d}
def Catalogue.twoDensity (C:Catalogue L)(A:Rows 2 n)(i:Occupied C.occ)(ε:ℝ): (Vec 2→Vec n)→Vec 2→ℝ≥0∞:=
  C.cylinderDensity i (commonQ C A i) (ContinuousLinearMap.id ℂ _) (cx (projected A L.frame i.val.2.val)) ε
theorem surface_det (T:Branch n 2)(g:Vec 2→Vec n)(u:Vec 2):
    GeneralBlade.normalDet T emptyRows g u=(fderiv ℂ (cx T∘g) u).det:=by
  let P:=GeneralBlade.pairBank (linearPoly (normalRow T 0)) (linearPoly (normalRow T 1)) emptyRows
  have eq:Weighted15.projected P g=cx T∘g:=by
    funext x j;fin_cases j <;>change eval (g x) (linearPoly _)=_ <;>rw [linearPoly_eval] <;>rfl
  change (fderiv ℂ (Weighted15.projected P g) u).det=_;rw [eq]
private def flipPairs (I:Type):((I×I)×(I×I))≃((I×I)×(I×I)):=
  ⟨fun ((b,l),a,k)=>((k,a),l,b),fun ((k,a),l,b)=>((b,l),a,k),fun _=>rfl,fun _=>rfl⟩
theorem revsum {I:Type}[Fintype I]{G:Type*}[AddCommMonoid G](A:I→I→I→I→G):
   (∑b,∑l,∑a,∑k,A k a l b)=∑s:I×I,∑t:I×I,A s.1 s.2 t.1 t.2:=by
  let h:=fun (x:(I×I)×(I×I))=>A x.1.1 x.1.2 x.2.1 x.2.2
  have eq:=Equiv.sum_comp (flipPairs I) h
  simpa only [Fintype.sum_prod_type,flipPairs,Equiv.coe_fn_mk,h] using eq
theorem space_diagonal (C:Catalogue L)(m:Model W e)(A:Rows 2 n){ε:ℝ}(ep:0<ε)
    (g:Vec 2→Vec n)(u:Vec 2)(ag:AnalyticAt ℂ g u):
    (∑b,∑l,∑a,∑k,C.spaceF A ε realVector k a l b (g u)*polyDet (doubleBank k a emptyRows) g u*
      conj (polyDet (doubleBank l b emptyRows) g u))=
    4*∑i:Occupied C.occ,((C.twoDensity A i ε g u).toReal:ℂ):=by
  rw [revsum];change GeneralBlade.chartAction C A LinearMap.id (realVector (g u)) ε emptyRows emptyRows g u=_
  rw [GeneralBlade.chartAction_sum C m _ _ _ ep _ _ _ _ ag];congr 1;apply Finset.sum_congr rfl;intro i _
  rw [surface_det,LinearMap.comp_id];unfold Catalogue.twoDensity Catalogue.cylinderDensity
  rw [detDensity,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (C.coefficient_bounds i _ ε _).1,ENNReal.toReal_ofReal (norm_nonneg _),mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq];push_cast;rfl
end EAC.ResultI.StrictCone.Newton16
end
