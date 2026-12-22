module
public import WeightedSquareImplicit15
public import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial Algebra
namespace EAC.ResultI.Weighted15
variable {B A:Type} [CommRing B] [CommRing A] [Algebra B A]

theorem square_presentation [Algebra.Etale B A] :
    ∃(ι:Type) (_:Fintype ι) (P:SubmersivePresentation B A ι ι),∀i,P.map i=i := by
  classical
  obtain ⟨ι,σ,hσ,hι,P,dim⟩:=(Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero.mp
    (inferInstance : Algebra.Etale B A)).out
  have lo:=P.card_relations_le_card_vars_of_isFinite
  change Nat.card ι-Nat.card σ=0 at dim
  let e:σ≃ι:=Equiv.ofBijective P.map ((Nat.bijective_iff_injective_and_card _).mpr
    ⟨P.map_inj,le_antisymm lo (Nat.sub_eq_zero_iff_le.mp dim)⟩)
  refine ⟨σ,Fintype.ofFinite σ,P.reindex e (Equiv.refl σ),fun i=>?_⟩
  exact e.symm_apply_apply i

theorem presentation_jacobian_regular {ι:Type} [Fintype ι]
    (P:SubmersivePresentation B A ι ι) (pid:∀i,P.map i=i) (τ:A→+*ℂ) :
    let β:=τ.comp (algebraMap B A)
    let y:ι→ℂ:=fun i=>τ (P.val i)
    Function.Injective (fderiv ℂ (fun x i=>eval₂Hom β x (P.relation i)) y) := by
  classical
  let β:=τ.comp (algebraMap B A)
  let y:ι→ℂ:=fun i=>τ (P.val i)
  let Φ:(ι→ℂ)→ι→ℂ:=fun x i=>eval₂Hom β x (P.relation i)
  let D:=(fderiv ℂ Φ y).toLinearMap
  let u:=τ.comp (algebraMap P.Ring A)
  have eqp (p:P.Ring):u p=eval₂Hom β y p:=by
    change τ (algebraMap P.Ring A p)=_
    rw [P.algebraMap_apply]
    exact map_eval₂Hom _ _ _ _
  have eq:D.toMatrix'=(u.mapMatrix P.jacobiMatrix).transpose:=by
    ext i j : 1
    change (fderiv ℂ (fun x i=>eval₂Hom β x (P.relation i)) y (Pi.single j 1)) i=_
    rw [fderiv_pi (fun i=>(poly_analytic_at β (P.relation i) y).differentiableAt)]
    change fderiv ℂ (fun x=>eval₂Hom β x (P.relation i)) y (Pi.single j 1)=u (P.jacobiMatrix j i)
    rw [fderiv_eval_single,P.jacobiMatrix_apply,pid,eqp]
  have dn:D.toMatrix'.det≠0:=by
    rw [eq, Matrix.det_transpose,← RingHom.map_det]
    exact (P.jacobian_isUnit.map τ).ne_zero ∘ (fun h=>by rw [P.jacobian_eq_jacobiMatrix_det];exact h)
  have im:=Matrix.mulVec_injective_of_det_mem_nonZeroDivisors (mem_nonZeroDivisors_iff_ne_zero.mpr dn)
  change Function.Injective D
  intro x z h
  apply im
  simpa only [LinearMap.toMatrix'_mulVec] using h
end EAC.ResultI.Weighted15
end
