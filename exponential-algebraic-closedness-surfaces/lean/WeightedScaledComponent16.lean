module
public import WeightedGaussAction16
public import WeightedSourceContact16
@[expose] public section
noncomputable section
open Set Filter Topology Algebra MvPolynomial
open scoped Classical
namespace EAC.ResultI.Weighted15
open Normal14 Return14
variable {A:Type} [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
variable {K:Type} [Field K] [Algebra ℂ K] {n:ℕ}
theorem scaled_surjective {J:Type} (v:J→K):Function.Surjective (aeval (R:=ℂ) (chartGen (K:=ℂ) v)):=by
  intro x
  have mx:x.val∈(aeval (R:=ℂ) v).range:=by rw [←Algebra.adjoin_range_eq_range_aeval];exact x.property
  obtain ⟨p,ep⟩:=mx;refine ⟨p,Subtype.ext ?_⟩
  exact (comp_aeval_apply (chartGen (K:=ℂ) v) (ScaledChart ℂ v).val p).trans ep

theorem integral_scaled_component (Q:Ideal A)[Q.IsPrime](v:Option (Fin n)→K)
    (α:ScaledChart ℂ v→ₐ[ℂ]A)(integral:α.toRingHom.IsIntegral)(t:A)(c:Fin n→A)(ht:t∈Q)
    (gen:∀j,α (chartGen v j)=j.elim t c):
    Algebra.IsIntegral (Algebra.adjoin ℂ (range (fun j=>Ideal.Quotient.mk Q (c j)))) (A⧸Q):=by
  let R:=ScaledChart ℂ v
  let B:=Algebra.adjoin ℂ (range (fun j=>Ideal.Quotient.mk Q (c j)))
  let q:=Ideal.Quotient.mkₐ ℂ Q
  let a:Option (Fin n)→B:=fun o=>o.elim 0 fun j=>⟨q (c j),Algebra.subset_adjoin (mem_range_self j)⟩
  have pv:∀o,q (α (chartGen v o))=a o:=by intro o;rw [gen];cases o with
       | none=>exact Ideal.Quotient.eq_zero_iff_mem.mpr ht
       | some j=>rfl
  have inside (r:R):q (α r)∈B:=by
    obtain ⟨p,rfl⟩:=scaled_surjective v r
    have id:(q.comp α) ∘ chartGen v=B.val∘a:=funext pv
    have e:=comp_aeval_apply (chartGen (K:=ℂ) v) (q.comp α) p
    change q (α (aeval (chartGen v) p))=aeval ((q.comp α)∘chartGen v) p at e
    rw [e,id];change aeval (fun i=>B.val (a i)) p∈B
    rw [←comp_aeval_apply a B.val];exact (aeval a p).property
  let j:R→ₐ[ℂ]B:=(q.comp α).codRestrict B inside
  letI:Algebra R A:=α.toRingHom.toAlgebra
  have compat:(algebraMap B (A⧸Q)).comp j.toRingHom=q.toRingHom.comp (algebraMap R A):=rfl
  constructor;intro b;obtain ⟨u,rfl⟩:=Ideal.Quotient.mk_surjective b
  exact IsIntegral.map_of_comp_eq j.toRingHom q.toRingHom compat (show IsIntegral R u from integral u)
end EAC.ResultI.Weighted15
end
