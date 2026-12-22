module
public import ECCountOriginalSecondMeasure16
public import StrictWeightedContactFreeze15
@[expose] public section
noncomputable section
set_option maxHeartbeats 1100000
open Set Filter Topology Metric MvPolynomial
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab StrictCone StrictCone.Freeze15 StrictCone.Freeze15.Hol Return14 Normal14
variable {k n:ℕ}{V:Set (Point n)}
theorem affine_laurent_dense (sf:Surface V)(A:Rows k n)(ai:Indep A)(p:Vec 2)(f:Vec 2→Vec n)
    (af:∀i,AnalyticAt ℂ (fun z=>f z i) p)(inside:∀ᶠz in 𝓝 p,f z∈addClosure V)
    (q:Fin 2→BP n)(read:∀i,(fun z=>eval (f z) (q i))=ᶠ[𝓝 p](fun z=>z i))
    (S:Finset (Row k))(coef:Row k→BP n)
    (vanish:∀ᶠz in 𝓝 p,∑r∈S,eval (f z) (coef r)*chi r (expo (addMap A (f z)))=0):
    ∀s∈addClosure V,∀r∈S,eval s (coef r)=0:=by
  classical
  choose u hu using fun j:Fin k=>(S.image (fun i:Row k=>-(i j))).finite_toSet.bddAbove
  let e(r:Row k):Fin k→₀ℕ:=Finsupp.equivFunOnFinite.symm (fun i=>(r i+u i).toNat)
  have ex(r)(hr:r∈S)(j:Fin k):(e r j:ℤ)=r j+u j:=by
    have b:-(r j)≤u j:=hu j (Finset.mem_image_of_mem _ hr)
    change ((r j+u j).toNat:ℤ)=_;omega
  have inj:Set.InjOn e S:=by
    intro i hi j hj eq;funext k
    have l:=ex i hi k;rw [eq,ex j hj k] at l;omega
  let P:MvPolynomial (Fin k) (BP n):=∑r∈S,monomial (e r) (coef r)
  have zpoly:∀ᶠz in 𝓝 p,eval₂ (eval (f z)) (fun i=>Complex.exp (eval (f z) (rowPolynomial (A i)))) P=0:=by
    filter_upwards [vanish] with z hit
    let y:=expo (addMap A (f z))
    have pmap:(fun i=>Complex.exp (eval (f z) (rowPolynomial (A i))))=y:=by funext i;rw [eval_row];rfl
    rw [pmap];unfold P;change (eval₂Hom (eval (f z)) y) _=_;rw [map_sum]
    apply Eq.trans _ (show (∑r∈S,eval (f z) (coef r)*chi r y)*chi u y=0 by rw [hit,zero_mul])
    rw [Finset.sum_mul];apply Finset.sum_congr rfl;intro r hr
    rw [eval₂Hom_monomial,Finsupp.prod_fintype _ _ (by simp),mul_assoc]
    congr 1
    rw [chi,chi,←Finset.prod_mul_distrib];apply Finset.prod_congr rfl;intro i _
    rw [←zpow_natCast,ex r hr i,zpow_add₀ (expo_torus _ i)]
  have all:=graph_dense p (addClosure V) f af inside (Pivot15.additive_prime sf.1.2.1) (Pivot15.additive_upper sf.2.2.2)
    q read (fun i=>rowPolynomial (A i)) (linear_row_free sf.1.2.2.1 A ai) P zpoly
  intro s hs r hr
  have zero:map (eval s) P=0:=MvPolynomial.funext fun x=>by simpa only [eval_map,map_zero] using all s hs x
  have atR:=congrArg (fun l:MvPolynomial (Fin k) ℂ=>l.coeff (e r)) zero
  change (map (eval s) P).coeff (e r)=(0:MvPolynomial (Fin k) ℂ).coeff (e r) at atR
  rw [coeff_map] at atR
  have cc:P.coeff (e r)=coef r:=by
    simp only [P,coeff_sum,coeff_monomial]
    apply Finset.sum_eq_single_of_mem r hr _ |>.trans
    · simp
    · intro i hi ir;rw [if_neg (fun eq=>ir (inj hi hr eq))]
  rw [cc] at atR;exact atR
end EAC.ResultI.Weighted15.Block16
end
