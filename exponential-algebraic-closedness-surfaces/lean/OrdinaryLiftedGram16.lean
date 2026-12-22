module
public import OrdinaryActualGram16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module MeasureTheory MvPolynomial
open scoped Classical ENNReal ComplexConjugate
namespace EAC.ResultI.StrictCone.Newton16
open EAC.Tropical Ordinary16 Toric16.General16 Normal14 Weighted15
variable {p n d e:ℕ} {W:Set (Point n)} {L:Layout W d}
def oneRow (r:Vec p→L[ℂ]ℂ):Fin 1→Normal14.BP p:=fun _=>Fan.linearPoly r
theorem normalDet_frame (T:Branch p 2)(r:Vec p→L[ℂ]ℂ)(g:Vec 3→Vec p)(u:Vec 3)(ag:AnalyticAt ℂ g u):
    normalDet T (oneRow r) g u=(fderiv ℂ (frameThree T r ∘ g) u).det:=by
  let P:=pairBank (Fan.linearPoly (normalRow T 0)) (Fan.linearPoly (normalRow T 1)) (oneRow r)
  let σ:Equiv.Perm (Fin 3):=Equiv.swap 1 2 * Equiv.swap 0 1
  have eq:Weighted15.projected (P ∘ σ) g=frameThree T r ∘ g:=by
    funext x j;fin_cases j <;>change eval (g x) (Fan.linearPoly _) = _ <;>rw [Fan.linearPoly_eval] <;>rfl
  have same:=polyDet_perm P σ g u ag
  simp only [σ,map_mul,Equiv.Perm.sign_swap (by decide:(1:Fin 3)≠2),Equiv.Perm.sign_swap (by decide:(0:Fin 3)≠1),neg_mul_neg,one_mul,Int.cast_one] at same
  have rot:polyDet (P ∘ σ) g u=polyDet P g u:=by simpa only [σ,Units.val_one,Int.cast_one,one_mul] using same
  change polyDet P g u=_;rw [←rot,polyDet,eq]
def liftedAction (C:Catalogue L)(A:Rows 2 n)(R:Branch p n)(ε:ℝ)
    (r q:Vec p→L[ℂ]ℂ)(g:Vec 3→Vec p)(u:Vec 3):ℂ:=chartAction C A R ε (oneRow r) (oneRow q) g u
def cellFrame (A:Rows 2 n)(C:Catalogue L)(R:Branch p n)(r:Vec p→L[ℂ]ℂ)(i:Occupied C.occ):Vec p→L[ℂ]Vec 3:=
    frameThree ((projected A L.frame i.val.2.val).comp R) r
theorem liftedAction_polar (C:Catalogue L)(m:Model W e)(A:Rows 2 n)(R:Branch p n){ε:ℝ}(ep:0<ε)
    (r q:Vec p→L[ℂ]ℂ)(g:Vec 3→Vec p)(u:Vec 3)(ag:AnalyticAt ℂ g u):
    liftedAction C A R ε r q g u=4*∑i:Occupied C.occ,(C.coefficient i (commonQ C A i) ε (realVector (phase R (g u))):ℂ)*
    (fderiv ℂ (cellFrame A C R r i∘g) u).det *conj (fderiv ℂ (cellFrame A C R q i∘g) u).det:=by
  rw [phase_re,liftedAction,chartAction_sum C m A R ep _ _ _ _ ag]
  simp only [normalDet_frame _ _ _ _ ag,cellFrame]
theorem liftedAction_diagonal (C:Catalogue L)(m:Model W e)(A:Rows 2 n)(R:Branch p n){ε:ℝ}(ep:0<ε)
    (r:Vec p→L[ℂ]ℂ)(g:Vec 3→Vec p)(u:Vec 3)(ag:AnalyticAt ℂ g u):
    liftedAction C A R ε r r g u=4*∑i:Occupied C.occ,((C.cylinderDensity i (commonQ C A i) (phase R) (cellFrame A C R r i) ε g u).toReal:ℂ):=by
  rw [liftedAction_polar C m A R ep r r g u ag];congr 1;apply Finset.sum_congr rfl;intro i _
  rw [Catalogue.cylinderDensity,detDensity,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (C.coefficient_bounds i _ ε _).1,ENNReal.toReal_ofReal (norm_nonneg _),mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq];push_cast;rfl
end EAC.ResultI.StrictCone.Newton16
end
