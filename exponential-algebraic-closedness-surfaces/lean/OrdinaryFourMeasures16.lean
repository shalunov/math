module
public import OrdinaryGramVectors16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ENNReal ContDiff ComplexConjugate
namespace EAC.ResultI.StrictCone.Newton16
open Weighted15 Fan EAC.Tropical Ordinary16 Toric16.General16 Normal14
variable {p n d e:ℕ} {W:Set (Point (n+1))} {L:Layout W d}
abbrev TestWeight (i j:Fin p)(k:Fin 4):Vec p→L[ℂ]ℂ:=
  ![projRow i,projRow j,pairRow i j 1,pairRow i j Complex.I] k
def polarWeight:Fin 4→ℂ:=![-(1+Complex.I)/2,-(1+Complex.I)/2,1/2,Complex.I/2]
theorem polar_four (J:Fin p→Fin p→ℂ)(i j:Fin p):
    J i j=∑k:Fin 4,polarWeight k*Weighted15.rowForm J (rowVector (TestWeight i j k)) (rowVector (TestWeight i j k)):=by
  have pr (h:Fin p):Weighted15.rowForm J (rowVector (projRow h)) (rowVector (projRow h))=J h h:=by
    simp only [Weighted15.rowForm,rowVector,proj_axis_eq,apply_ite,map_zero,map_one];simp [ite_mul,mul_ite]
  have pair (c:ℂ):Weighted15.rowForm J (rowVector (pairRow i j c)) (rowVector (pairRow i j c))=
      J i i+conj c*J i j+c*J j i+(c*conj c)*J j j:=hermitian_pair_sum i j c J
  rw [Fin.sum_univ_four]
  change J i j=-(1+Complex.I)/2*Weighted15.rowForm J (rowVector (projRow i)) (rowVector (projRow i))+
       -(1+Complex.I)/2*Weighted15.rowForm J (rowVector (projRow j)) (rowVector (projRow j))+
       1/2*Weighted15.rowForm J (rowVector (pairRow i j 1)) (rowVector (pairRow i j 1))+
       Complex.I/2*Weighted15.rowForm J (rowVector (pairRow i j Complex.I)) (rowVector (pairRow i j Complex.I))
  rw [pr,pr,pair,pair,map_one,Complex.conj_I]
  simp only [one_mul,mul_one,mul_neg,Complex.I_mul_I,neg_neg]
  ring_nf;simp only [Complex.I_sq] <;>ring
theorem plot_polar (C:Catalogue L)(m:Model W e)(A:Rows 2 (n+1))(R:Branch p (n+1)){ε:ℝ}(ep:0<ε)(i j:Fin p)(g:Vec 3→Vec p)(u:Vec 3)(an:AnalyticAt ℂ g u):
    liftedAction C A R ε (projRow i) (projRow j) g u=
    ∑k:Fin 4,polarWeight k*liftedAction C A R ε (TestWeight i j k) (TestWeight i j k) g u:=by
  simpa only [←liftedAction_expand C m A R ep _ _ _ _ an] using polar_four (fun a b=>liftedAction C A R ε (projRow a) (projRow b) g u) i j
theorem entry_measures {S:Set (Vec p)}{π:Vec p→L[ℂ]Vec 3}(pr:ClosedPrime S)(up:¬AtLeast S id 4)(B:TraceBank S π)
    (C:Catalogue L)(m:Model W e)(A:Rows 2 (n+1))(R:Branch p (n+1)){ε:ℝ}(ep:0<ε)(i j:Fin p)(f:Vec p→ℂ)(fc:Continuous f)(fk:HasCompactSupport f):
    fourEntry S π (C.matrixField A R ε) i j f=4*∑k:Fin 4,polarWeight k*∫x,f x ∂measureRow C A R B ε (TestWeight i j k):=by
  let T:=fun k:Fin 4=>plottedTest (S:=S) π C A R ε (TestWeight i j k) (TestWeight i j k) f
  have good k:=gram_measure pr up C m A R B ep (TestWeight i j k) f fc fk
  have eq:plottedTest (S:=S) π C A R ε (projRow i) (projRow j) f=fun u=>∑k:Fin 4,polarWeight k*T k u:=by
    funext u;by_cases h:Nonempty (FiberFrame S π u)
    · simp only [plottedTest,T,frameTrace,dif_pos h,plot_polar C m A R ep i j _ u ((Classical.choice h).good.self_of_nhds.1 _),Finset.mul_sum]
      rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro k _;apply Finset.sum_congr rfl;intro q _;ring
    · simp [plottedTest,T,frameTrace,h]
  rw [←(gram_entry pr up π C m A R ep i j f fc fk).2,eq,integral_finsetSum _ (fun k _=>(good k).1.const_mul _),Finset.mul_sum]
  apply Finset.sum_congr rfl;intro k _;rw [integral_const_mul];change polarWeight k*(∫u,plottedTest (S:=S) π C A R ε _ _ f u)=_
  rw [(good k).2];ring
end EAC.ResultI.StrictCone.Newton16
end
