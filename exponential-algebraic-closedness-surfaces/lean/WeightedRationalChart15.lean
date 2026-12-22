module
public import WeightedPrescribedRoot15
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial Cardinal
open scoped Classical
namespace EAC.ResultI.Weighted15
open Normal14 Return14 Count.HP.Path.Relative
variable {n d:ℕ}

structure RootChart (S:Set (Vec n)) (P:Fin d→BP n) where
  primitive:BP n
  m:Polynomial (BP d)
  D:BP d
  num:Fin n→Polynomial (BP d)
  den:Fin n→BP d
  mon:m.Monic
  pos:0<m.natDegree
  nz:D≠0
  denominators:∀v,eval v D≠0→∀i,eval v (den i)≠0
  full:∀v,eval v D≠0→∀t,(spec m v).eval t=0→(spec m v).derivative.eval t≠0 ∧
    let x:=fun i=>height (num i) (v,t)/eval v (den i)
    x∈S ∧ (fun i=>eval x (P i))=v ∧ eval x primitive=t
  back:∀x∈S,let v:=fun i=>eval x (P i)
              let t:=eval x primitive
              eval v D≠0→(spec m v).eval t=0 ∧ ∀i,x i=height (num i) (v,t)/eval v (den i)

/-- Finite inverse algebraic functions of exactly the specified generically
finite map. Formulas and denominators are common to all roots and all bases. -/
theorem prescribed_root_chart (S:Set (Vec n)) (pr:ClosedPrime S) (up:¬AtLeast S id (d+1))
    (P:Fin d→BP n) (dom:Dominant S (fun x i=>eval x (P i))):Nonempty (RootChart S P):=by
  let R:=CoordRing S
  letI:(coordIdeal S).IsPrime:=coordPrime S pr
  let z:Fin d→R:=fun i=>Ideal.Quotient.mk _ (P i)
  let π:Vec n→Vec d:=fun x i=>eval x (P i)
  have evalz (x:Vec n) (hx:x∈S) (i):atPoint S x hx (z i)=π x i:=rfl
  have ind:AlgebraicIndependent ℂ z:=algebraicIndependent_iff.mpr fun f h=>by
    apply MvPolynomial.funext;intro u
    have zero (x) (xs:x∈S):eval (π x) f=0:=by
      have e:=congrArg (atPoint S x xs) h;rw [comp_aeval_apply,map_zero] at e
      exact e
    exact (dom _ (poly_eval f) zero u).trans (map_zero _).symm
  letI:Algebra (BP d) R:=(aeval (R:=ℂ) z).toRingHom.toAlgebra
  letI:IsScalarTower ℂ (BP d) R:=IsScalarTower.of_algebraMap_eq fun c=>((aeval (R:=ℂ) z).commutes c).symm
  letI:FaithfulSMul (BP d) R:=(faithfulSMul_iff_algebraMap_injective ..).mpr ind
  let K:=FractionRing R
  have deg:Algebra.trdeg ℂ R=d:=le_antisymm (coordinate_degree S pr up) (by simpa only [Cardinal.mk_fin] using ind.cardinalMk_le_trdeg)
  obtain ⟨b,bas⟩:=exists_isTranscendenceBasis ℂ R
  letI:Algebra.IsAlgebraic R K:=IsLocalization.isAlgebraic K (nonZeroDivisors R)
  have kd:Algebra.trdeg ℂ K=d:=((bas.algebraMap_comp (A:=K)).cardinalMk_eq_trdeg.symm.trans bas.cardinalMk_eq_trdeg).trans deg
  letI:Algebra.IsAlgebraic (BP d) K:=alg_of_equal_finite_degree (by simp [BP,MvPolynomial.trdeg_of_isDomain]) kd
  letI:Algebra.IsAlgebraic (BP d) R:=Algebra.IsAlgebraic.of_injective (IsScalarTower.toAlgHom (BP d) R K) (IsFractionRing.injective R K)
  obtain ⟨w,m,D,N,C,mon,pos,nz,cover⟩:=algebraic_root_coordinates (d:=d) (variableAt S) (variableAt_spans S) (fun i=>Algebra.IsAlgebraic.isAlgebraic _)
  obtain ⟨W,hw⟩:=Ideal.Quotient.mk_surjective w
  have xbase (τ:R→ₐ[ℂ]ℂ):baseValue (d:=d) τ=π (fun i=>τ (variableAt S i)):=by
    funext i;change τ ((aeval z) (X i))=eval _ (P i);rw [aeval_X];exact affine_place_eval τ (P i)
  have xprim (τ:R→ₐ[ℂ]ℂ):eval (fun i=>τ (variableAt S i)) W=τ w:=(affine_place_eval τ W).symm.trans (congrArg τ hw)
  refine ⟨⟨W,m,D,N,C,mon,pos,nz,fun v good=>(cover v good).1,?_,?_⟩⟩
  · intro v good t root;obtain ⟨simple,τ,o,ht⟩:=(cover v good).2.1 t root
    have eq:(fun i=>τ (variableAt S i))=(fun i=>height (N i) (v,t)/eval v (C i)):=funext fun i=>ht ▸ ((cover v good).2.2 τ o).2 i
    dsimp only;rw [←eq];refine ⟨simple,affine_place_actual pr τ,(xbase τ).symm.trans ?_,(xprim τ).trans ht⟩
    exact funext fun i=>(o (X i)).trans (aeval_X v i)
  · intro x xs;dsimp only;intro good
    let τ:=atPoint S x xs
    have xv:(fun i=>τ (variableAt S i))=x:=funext (atPoint_var S x xs)
    have xb:baseValue (d:=d) τ=π x:=(xbase τ).trans (congrArg π xv)
    have xp:eval x W=τ w:=xv ▸ xprim τ
    have over:τ.comp (IsScalarTower.toAlgHom ℂ (BP d) R)=aeval (π x):=by
      apply MvPolynomial.algHom_ext;intro i;rw [aeval_X];exact congrFun xb i
    have o:overPlace (aeval (π x)) τ:=fun b=>DFunLike.congr_fun over b
    rw [xp];obtain ⟨root,mark⟩:=(cover _ good).2.2 τ o
    exact ⟨root,fun i=>(atPoint_var S x xs i).symm.trans (mark i)⟩
end EAC.ResultI.Weighted15
end
