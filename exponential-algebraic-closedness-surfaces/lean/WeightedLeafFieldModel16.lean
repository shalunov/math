module
public import WeightedLeafFunctionField16
@[expose] public section
noncomputable section
open Algebra
namespace EAC.ResultI.Weighted15.Leaf16
theorem func_field_model {R E:Type}[CommRing R][IsDomain R][Algebra ℂ R][Field E][Algebra ℂ E]
    (φ:R→ₐ[ℂ]E)(inj:Function.Injective φ):
    ∃(L:IntermediateField ℂ E)(e:FractionRing R≃ₐ[ℂ]L), trdeg ℂ L=trdeg ℂ R ∧ ∀x:R,((e (algebraMap R _ x):L):E)=φ x:=by
  let T:=FractionRing R
  let f:T→ₐ[ℂ]E:=IsFractionRing.liftAlgHom inj
  refine ⟨f.fieldRange,f.equivFieldRange,?_,?_⟩
  · have z:trdeg R T=0:=trdeg_eq_zero_iff.mpr (IsLocalization.isAlgebraic (S:=T) (nonZeroDivisors R))
    have eq:=trdeg_add_eq ℂ R (A:=T)
    rw [z,add_zero] at eq
    exact f.equivFieldRange.trdeg_eq.symm.trans eq.symm
  · intro x;exact IsFractionRing.lift_algebraMap (K:=T) (g:=φ.toRingHom) inj x
end EAC.ResultI.Weighted15.Leaf16
end
