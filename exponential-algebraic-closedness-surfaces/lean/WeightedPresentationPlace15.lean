module
public import WeightedEtalePresentation15
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial Algebra
namespace EAC.ResultI.Weighted15
variable {B A:Type} [CommRing B] [CommRing A] [Algebra B A]

theorem place_of_solution {ι σ:Type} (P:Presentation B A ι σ)
    (β:B→+*ℂ) (x:ι→ℂ) (h:∀j,eval₂Hom β x (P.relation j)=0) :
    ∃ω:A→+*ℂ,ω.comp (algebraMap B A)=β ∧
      (∀s,ω s=eval₂Hom β x (P.σ s)) ∧ ∀i,ω (P.val i)=x i := by
  let g:=eval₂Hom β x
  have kill:P.ker≤RingHom.ker g:=by
    rw [←P.span_range_relation_eq_ker,Ideal.span_le]
    rintro _ ⟨j,rfl⟩;exact h j
  let l:=Ideal.Quotient.lift P.ker g kill
  let ω:=l.comp P.quotientEquiv.symm.toRingHom
  have ev (q:P.Ring):ω (algebraMap P.Ring A q)=g q:=by
    change l (P.quotientEquiv.symm (P.quotientEquiv (Ideal.Quotient.mk P.ker q)))=_
    rw [P.quotientEquiv.symm_apply_apply];rfl
  refine ⟨ω,?_,fun s=>?_,fun i=>?_⟩
  · ext b
    have e:algebraMap P.Ring A (C b)=algebraMap B A b:=by rw [P.algebraMap_apply,aeval_C]
    exact (congrArg ω e.symm).trans ((ev _).trans (eval₂Hom_C ..))
  · exact (congrArg ω (show algebraMap P.Ring A (P.σ s)=s from
      (P.algebraMap_apply _).trans (P.aeval_val_σ _)).symm).trans (ev _)
  · exact (congrArg ω (show algebraMap P.Ring A (X i)=P.val i from
      (P.algebraMap_apply _).trans (aeval_X ..)).symm).trans ((ev _).trans (eval₂Hom_X' ..))

theorem specialization_at_solution {ι σ:Type} (P:Presentation B A ι σ)
    (τ:A→+*ℂ) (q:P.Ring) :
    eval₂Hom (τ.comp (algebraMap B A)) (τ∘P.val) q=τ (algebraMap P.Ring A q) := by
  rw [P.algebraMap_apply]
  exact (map_eval₂Hom _ _ _ _).symm
end EAC.ResultI.Weighted15
end
