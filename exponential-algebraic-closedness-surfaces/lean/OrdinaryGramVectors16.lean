module
public import OrdinaryPlottedEntry16
public import WeightedTripleTail15
public import WeightedFullPositivity15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ENNReal ContDiff ComplexConjugate
namespace EAC.ResultI.StrictCone.Newton16
open Weighted15 Fan EAC.Tropical Ordinary16 Toric16.General16 Normal14
variable {p n d e:ℕ} {W:Set (Point n)} {L:Layout W d}
def rowVector (a:Vec p→L[ℂ]ℂ):Vec p:=fun i=>a (StrictCone.axis i)
theorem normal_expand (T:Branch p 2)(a:Vec p→L[ℂ]ℂ)(g:Vec 3→Vec p)(u:Vec 3)(ag:AnalyticAt ℂ g u):
    normalDet T (oneRow a) g u=∑i,rowVector a i*normalDet T (oneRow (projRow i)) g u:=by
  let P:=linearPoly (normalRow T 0);let Q:=linearPoly (normalRow T 1)
  change polyDet (triplePoly P Q (linearPoly a)) g u=_
  rw [triplePoly_tail _ _ _ _ _ ag];apply Finset.sum_congr rfl;intro i _
  have h:oneRow (projRow i)=fun _:Fin 1=>X i:=funext (fun _=>coordinatePoly i)
  rw [h];rfl
theorem finite_gram_expand {J:Type*}[Fintype J](w:J→ℂ)(D:J→Fin p→ℂ)(a b:Vec p):
    (∑k,w k*(∑i,a i*D k i)*conj (∑j,b j*D k j))=Weighted15.rowForm (fun i j=>∑k,w k*D k i*conj (D k j)) a b:=by
  let H:=fun (k:J)(s:Fin p×Fin p)=>(a s.1*conj (b s.2))*(w k*D k s.1*conj (D k s.2))
  have eq (k:J):w k*(∑i,a i*D k i)*conj (∑j,b j*D k j)=∑s:Fin p×Fin p,H k s:=by
    rw [map_sum,mul_assoc,Finset.sum_mul_sum,Finset.mul_sum]
    simp only [H,Fintype.sum_prod_type,Finset.mul_sum,map_mul]
    apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _;ring
  simp only [eq];rw [Finset.sum_comm]
  simp only [H,Fintype.sum_prod_type,Weighted15.rowForm,Finset.mul_sum]
theorem liftedAction_expand (C:Catalogue L)(m:Model W e)(A:Rows 2 n)(R:Branch p n){ε:ℝ}(ep:0<ε)(a b:Vec p→L[ℂ]ℂ)
    (g:Vec 3→Vec p)(u:Vec 3)(ag:AnalyticAt ℂ g u):
    liftedAction C A R ε a b g u=Weighted15.rowForm (fun i j=>liftedAction C A R ε (projRow i) (projRow j) g u) (rowVector a) (rowVector b):=by
  let w:=fun i:Occupied C.occ=>(C.coefficient i (commonQ C A i) ε (R (imRead p (g u))):ℂ)
  let D:=fun (i:Occupied C.occ) (k:Fin p)=>normalDet ((projected A L.frame i.val.2.val).comp R) (oneRow (projRow k)) g u
  have eq:=finite_gram_expand w D (rowVector a) (rowVector b)
  simp only [liftedAction,chartAction_sum C m A R ep _ _ _ _ ag]
  rw [show (∑i:Occupied C.occ,w i*normalDet ((projected A L.frame i.val.2.val).comp R) (oneRow a) g u*conj (normalDet ((projected A L.frame i.val.2.val).comp R) (oneRow b) g u))=Weighted15.rowForm (fun i j=>∑k,w k*D k i*conj (D k j)) (rowVector a) (rowVector b) by
    simpa only [D,←normal_expand _ _ _ _ ag] using eq]
  dsimp only [Weighted15.rowForm,w,D];simp only [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _;ring
end EAC.ResultI.StrictCone.Newton16
end
