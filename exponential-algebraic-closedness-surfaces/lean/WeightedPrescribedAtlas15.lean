module
public import WeightedPrescribedSheets15
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial Cardinal
open scoped Classical
namespace EAC.ResultI.Weighted15
open Normal14 Return14 Count.HP.Path.Relative
variable {n d:ℕ}

/-- The polynomial map is supplied by the caller, not chosen by Noether
normalization. From dominance and the dimension bound, *all* actual fibers
above one principal open are locally finite analytic disjoint sheets. -/
theorem prescribed_projection_atlas (S:Set (Vec n)) (pr:ClosedPrime S) (up:¬AtLeast S id (d+1))
    (P:Fin d→MvPolynomial (Fin n) ℂ) (dom:Dominant S (fun x i=>eval x (P i))):
    ∃D:BP d,D≠0 ∧ (∃x∈S,eval (fun i=>eval x (P i)) D≠0) ∧
      ∀u:Vec d,eval u D≠0→Nonempty (FiberFrame S (fun x i=>eval x (P i)) u):=by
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
  obtain ⟨D,dn,raw⟩:=algebraic_full_sheets (d:=d) (variableAt S) (variableAt_spans S) (fun i=>Algebra.IsAlgebraic.isAlgebraic _)
  have base (τ:R→ₐ[ℂ]ℂ) (x:Vec n) (hx:∀k,τ (variableAt S k)=x k):baseValue (d:=d) τ=π x:=by
    funext i
    change τ ((aeval z) (X i))=eval x (P i)
    rw [aeval_X];exact (affine_place_eval τ (P i)).trans (congrArg (fun y=>eval y (P i)) (funext hx))
  refine ⟨D,dn,?_,?_⟩
  · by_contra! no
    apply dn;apply MvPolynomial.funext;intro u
    exact (dom _ (poly_eval D) no u).trans (map_zero _).symm
  intro u du;obtain ⟨J,g,loc⟩:=raw u du
  refine ⟨⟨J,g,?_⟩⟩
  filter_upwards [loc] with v h
  refine ⟨h.1,h.2.1,?_⟩
  ext x;constructor
  · rintro ⟨xs,px⟩
    have e:baseValue (d:=d) (atPoint S x xs)=v:=(base _ _ (atPoint_var S x xs)).trans px
    have ov:(atPoint S x xs).comp (IsScalarTower.toAlgHom ℂ (BP d) R)=aeval v:=by
      apply MvPolynomial.algHom_ext;intro j;rw [aeval_X];exact congrFun e j
    obtain ⟨i,vals⟩:=h.2.2.2 (atPoint S x xs) (fun b=>DFunLike.congr_fun ov b)
    exact ⟨i,funext fun k=>(vals k).symm.trans (atPoint_var S x xs k)⟩
  · rintro ⟨i,rfl⟩;obtain ⟨τ,over,vals⟩:=h.2.2.1 i
    have e:(fun k=>τ (variableAt S k))=g i v:=funext vals
    change g i v∈S∩π ⁻¹' {v};constructor
    · rw [←e];exact affine_place_actual pr τ
    · exact (base τ _ vals).symm.trans (funext fun j=>(over (X j)).trans (aeval_X v j))
end EAC.ResultI.Weighted15
end
