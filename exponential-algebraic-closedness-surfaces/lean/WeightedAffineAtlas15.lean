module
public import WeightedFullSheets15
public import WeightedCutMultiple15
public import StrictNormalDense14
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial Cardinal
open scoped Classical
namespace EAC.ResultI.Weighted15
open Normal14 Return14

theorem affine_place_eval {n:ℕ} {S:Set (Vec n)} (τ:CoordRing S→ₐ[ℂ]ℂ)
    (P:MvPolynomial (Fin n) ℂ):
    τ (Ideal.Quotient.mk _ P)=eval (fun i=>τ (variableAt S i)) P:=by
  have h:τ.comp (Ideal.Quotient.mkₐ ℂ (coordIdeal S))=aeval (fun i=>τ (variableAt S i)):=by
    apply MvPolynomial.algHom_ext;intro i;rw [aeval_X];rfl
  exact DFunLike.congr_fun h P

theorem affine_place_actual {n:ℕ} {S:Set (Vec n)} (pr:ClosedPrime S) (τ:CoordRing S→ₐ[ℂ]ℂ):
    (fun i=>τ (variableAt S i))∈S:=by
  apply pr.2.1;intro f poly vanish
  obtain ⟨P,id⟩:=as_polynomial poly
  have z:Ideal.Quotient.mk (coordIdeal S) P=0:=Ideal.Quotient.eq_zero_iff_mem.mpr (fun x hx=>(id x).symm.trans (vanish x hx))
  rw [id,←affine_place_eval,z,map_zero]

theorem affine_chart_dimension {n e:ℕ} {S:Set (Vec n)} (pr:ClosedPrime S) (lo:AtLeast S id e)
    (up:¬AtLeast S id (e+1)):Algebra.trdeg ℂ (CoordRing S)=e:=by
  letI:(coordIdeal S).IsPrime:=coordPrime S pr
  apply le_antisymm (coordinate_degree S pr up)
  obtain ⟨b,dom⟩:=lo
  let y:Fin e→CoordRing S:=fun i=>variableAt S (b i)
  have ai:AlgebraicIndependent ℂ y:=algebraicIndependent_iff.mpr (fun P h=>by
    apply MvPolynomial.funext
    intro z
    have val:=dom _ (poly_eval P) (fun x hx=>by
      have hz:=congrArg (atPoint S x hx) h;rw [MvPolynomial.comp_aeval_apply,map_zero] at hz;simpa only [y,atPoint_var,aeval_eq_eval,id_eq] using hz) z
    simpa only [map_zero] using val)
  simpa only [Cardinal.mk_fin] using ai.cardinalMk_le_trdeg

/-- A single polynomial projection actually covers a principal-open part of
the entire prime affine graph by finitely many disjoint holomorphic sheets
over the base near *every* nonexceptional quotient value. -/
theorem affine_generic_atlas {n e:ℕ} (S:Set (Vec n)) (pr:ClosedPrime S) (lo:AtLeast S id e) (up:¬AtLeast S id (e+1)):
    ∃(P:Fin e→MvPolynomial (Fin n) ℂ) (D:MvPolynomial (Fin e) ℂ),D≠0 ∧
      let π:Vec n→Vec e:=fun x i=>eval x (P i)
      (∃x∈S,eval (π x) D≠0) ∧ ∀u:Vec e,eval u D≠0→
        ∃(J:Finset ℂ) (g:↥J→Vec e→Vec n),∀ᶠ v in 𝓝 u,
          (∀i,AnalyticAt ℂ (g i) v) ∧ Function.Injective (fun i=>g i v) ∧
          S∩π ⁻¹' {v}=range (fun i=>g i v):=by
  letI:(coordIdeal S).IsPrime:=coordPrime S pr
  obtain ⟨d,b,bi,int⟩:=exists_integral_inj_algHom_of_fg ℂ (CoordRing S)
  letI:Algebra (BP d) (CoordRing S):=b.toRingHom.toAlgebra
  letI:IsScalarTower ℂ (BP d) (CoordRing S):=IsScalarTower.of_algebraMap_eq fun z=>(b.commutes z).symm
  letI:FaithfulSMul (BP d) (CoordRing S):=(faithfulSMul_iff_algebraMap_injective ..).mpr bi
  letI:Algebra.IsIntegral (BP d) (CoordRing S):=⟨int⟩
  have de:d=e:=by
    obtain ⟨v,vb⟩:=exists_isTranscendenceBasis ℂ (BP d)
    have eq:=vb.cardinalMk_eq_trdeg.symm.trans (vb.algebraMap_comp (A:=CoordRing S)).cardinalMk_eq_trdeg
    simpa [BP,affine_chart_dimension pr lo up] using eq
  subst e
  choose P Peq using fun i:Fin d=>Ideal.Quotient.mk_surjective (b (X i))
  let π:Vec n→Vec d:=fun x i=>eval x (P i)
  have pb (τ:CoordRing S→ₐ[ℂ]ℂ):baseValue (d:=d) τ=π (fun k=>τ (variableAt S k)):=by
    funext i;exact (congrArg τ (Peq i).symm).trans (affine_place_eval τ (P i))
  have xp (x:Vec n) (xS:x∈S):baseValue (d:=d) (atPoint S x xS)=π x:=by
    rw [pb];simp only [atPoint_var]
  obtain ⟨D,dn,charts⟩:=normalized_full_sheets (d:=d) (variableAt S) (variableAt_spans S)
  refine ⟨P,D,dn,?_,?_⟩
  · by_contra! h
    apply (bi.ne dn);rw [map_zero]
    apply points_separate;intro x hx
    have o:=over_baseValue (d:=d) (atPoint S x hx) D
    rw [xp] at o;exact o.trans (h x hx)
  intro u good
  obtain ⟨J,g,localg⟩:=charts u good
  refine ⟨J,g,?_⟩
  filter_upwards [localg] with v hv
  refine ⟨hv.1,hv.2.1,?_⟩
  ext x;constructor
  · rintro ⟨xS,xv⟩
    have eq:baseValue (d:=d) (atPoint S x xS)=v:=(xp x xS).trans xv
    obtain ⟨i,hi⟩:=hv.2.2.2 _ (eq ▸ over_baseValue (d:=d) (atPoint S x xS))
    exact ⟨i,funext fun k=>(hi k).symm.trans (atPoint_var S x xS k)⟩
  · rintro ⟨i,rfl⟩
    obtain ⟨τ,over,vals⟩:=hv.2.2.1 i
    have id:(fun k=>τ (variableAt S k))=g i v:=funext vals
    change g i v∈S∩π ⁻¹' {v}
    rw [←id]
    exact ⟨affine_place_actual pr τ,(pb τ).symm.trans (funext fun j=> (over (X j)).trans (aeval_X v j))⟩
end EAC.ResultI.Weighted15
end
