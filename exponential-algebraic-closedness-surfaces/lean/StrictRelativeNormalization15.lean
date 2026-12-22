module
public import StrictPureFibreJoin15
@[expose] public section
noncomputable section
open Set MvPolynomial Algebra
open scoped Classical
namespace EAC.ResultI.Return14
variable {K H J:Type} [Field K] [Field H] [Algebra K H] [Fintype J]
/-- Explicit finite data from Noether normalization of the generic fiber: independent relative
parameters, polynomial expressions for them in the given generators, and monic integral
relations for EVERY original generator. All coefficients lie in the base function field. -/
theorem generic_normalization_data (z:J→H) :
    ∃d,∃w:Fin d→H, AlgebraicIndependent K w ∧
    (∀j,∃A:MvPolynomial J K,aeval z A=w j) ∧
    (∀i,∃F:Polynomial (MvPolynomial (Fin d) K),F.Monic ∧ F.eval₂ (aeval w).toRingHom (z i)=0) := by
  let σ:=aeval (R:=K) z
  let W:=σ.range
  letI : Algebra.FiniteType K W:=Algebra.FiniteType.of_surjective σ.rangeRestrict σ.rangeRestrict_surjective
  obtain ⟨d,g,inj,int⟩:=exists_integral_inj_algHom_of_fg K W
  let w (j:Fin d):= (g (X j)).val
  have e : aeval w=W.val.comp g := by ext j; simp [w]
  refine ⟨d,w,algebraicIndependent_iff_injective_aeval.mpr (e ▸ W.subtype_injective.comp inj),fun j=>(g (X j)).property,fun i=>?_⟩
  have zi : z i∈W:=⟨X i,aeval_X z i⟩
  obtain ⟨F,mon,eq⟩:=int (⟨z i,zi⟩:W)
  refine ⟨F,mon,?_⟩
  have image:=congrArg W.val eq
  change W.val.toRingHom (F.eval₂ g.toRingHom (⟨z i,zi⟩:W))=0 at image
  rw [Polynomial.hom_eval₂] at image
  rw [e]; exact image
end EAC.ResultI.Return14
end
