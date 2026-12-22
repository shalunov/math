module
public import WeightedIsolatedComponent16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical
namespace EAC.ResultI.Weighted15
open Normal14 Return14 Count.HP.Path.Relative.Slab
variable {A:Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] {n d:ℕ}
/-- Original (unrotated) coordinate points of the chosen prime component. -/
def componentImage (Q:Ideal A)(c:Fin n→A):Set (Vec n):=(fun τ:Places A=>τ∘c) '' placeVariety Q
theorem projection_independent (Q:Ideal A)[Q.IsPrime](c:Fin n→A)(P:Fin d→BP n)
    (dom:Dominant (componentImage Q c) (fun x i=>eval x (P i))):
    AlgebraicIndependent ℂ ((Ideal.Quotient.mkₐ ℂ Q)∘(aeval c∘P)):=by
  let z:=aeval (R:=ℂ) c ∘ P
  let q:=Ideal.Quotient.mkₐ ℂ Q
  apply algebraicIndependent_iff.mpr;intro p eq
  have me:aeval z p∈Q:=Ideal.Quotient.eq_zero_iff_mem.mp (show q (aeval z p)=0 from (comp_aeval_apply z q p).trans eq)
  apply MvPolynomial.funext;intro y
  apply (Eq.trans (dom _ (poly_eval p) ?_ y) (map_zero _).symm)
  rintro _ ⟨τ,mem,rfl⟩
  have ev:τ∘z=(fun i=>eval (τ∘c) (P i)):=funext (fun i=>comp_aeval_apply c τ (P i))
  have e:=mem _ me;rw [comp_aeval_apply] at e;change aeval (τ∘z) p=0 at e;rw [ev,aeval_eq_eval] at e;exact e

theorem lower_cut_polynomial {R:Type} [CommRing R] [IsDomain R] [Algebra ℂ R] (z:Fin d→R)(f:R)(nz:f≠0)
    (upper:∀m (v:Fin m→R),AlgebraicIndependent ℂ v→m≤d):
    ∃P:BP d,P≠0 ∧ f∣aeval z P:=by
  let H:=Ideal.span ({f}:Set R);let q:=Ideal.Quotient.mkₐ ℂ H
  have killed:q f=0:=Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  by_contra! no
  have bad:AlgebraicIndependent ℂ (q∘z):=algebraicIndependent_iff.mpr fun p van=>by
    by_contra nzp
    apply no p nzp
    apply Ideal.mem_span_singleton.mp
    exact Ideal.Quotient.eq_zero_iff_mem.mp (show q (aeval z p)=0 from (comp_aeval_apply z q p).trans van)
  have:=cut_dimension q (Ideal.Quotient.mkₐ_surjective ℂ H) nz killed upper _ bad;omega

theorem projected_place_guard [IsDomain A] (t:A) (tn:t≠0)(Q:Ideal A)[Q.IsPrime](ht:t∈Q)
    (z:Fin d→A)(f:A)(nf:f∉Q)
    (upper:∀m (v:Fin m→A),AlgebraicIndependent ℂ v→m≤d+1):
    ∃D:BP d,D≠0 ∧ ∀τ∈placeVariety Q,eval (τ∘z) D≠0→τ f≠0:=by
  let q:=Ideal.Quotient.mkₐ ℂ Q
  have killed:q t=0:=Ideal.Quotient.eq_zero_iff_mem.mpr ht
  have ub (m:ℕ)(v:Fin m→A⧸Q)(h:AlgebraicIndependent ℂ v):m≤d:=by
    have:=cut_dimension q (Ideal.Quotient.mkₐ_surjective ℂ Q) tn killed upper _ h;omega
  obtain ⟨D,dn,h,eq⟩:=lower_cut_polynomial (q∘z) (q f) (fun a=>nf (Ideal.Quotient.eq_zero_iff_mem.mp a)) ub
  refine ⟨D,dn,fun τ mem ok zero=>ok ?_⟩
  let ν:=Ideal.Quotient.liftₐ Q τ mem
  have e:=congrArg ν eq
  rw [comp_aeval_apply,map_mul] at e
  change eval (τ∘z) D=τ f*ν h at e
  simpa only [zero,zero_mul] using e
end EAC.ResultI.Weighted15
end
