module
public import WeightedLeafPaired16
@[expose] public section
noncomputable section
open Set Matrix Algebra MvPolynomial
namespace EAC.ResultI.Weighted15.Leaf16
open Count.HP.Path.Relative StrictCone
variable {n k:ℕ} {K:Type}[Field K][Algebra ℂ K] {V:Set (Point n)} {q:(Point n→ℂ)→ₐ[ℂ]K}
theorem old_equations (hc:ClosedG V)(hq:Generic V q)(A:Rows k n)(P:MvPolynomial (Slots n k) ℂ):
    aeval (oldSlot q A) P=0 ↔∀p∈V,eval (signals p∘labels A) P=0:=by
  let φ:OldRing q A→ₐ[ℂ]K:=(oldFieldIn q A).comp (OldRing q A).val
  have e:(fun i=>φ (oldSlot q A i))=values q∘labels A:=funext (read_exact hc hq A)
  have inj:Function.Injective φ:=(oldFieldIn q A).injective.comp Subtype.val_injective
  rw [←inj.eq_iff]
  rw [map_zero,comp_aeval_apply,e]
  exact signal_equations hc hq (labels A) P
theorem old_place {L:Type}[Field L][Algebra ℂ L] (hc:ClosedG V)(hq:Generic V q)(A:Rows k n)
    (z:Slots n k→L)(ideal:∀P:MvPolynomial (Slots n k) ℂ,(∀p∈V,eval (signals p∘labels A) P=0)→aeval z P=0):
    ∃φ:OldRing q A→ₐ[ℂ]L,∀i,φ (oldSlot q A i)=z i:=by
  let a:=reads q A;let g:=aeval (R:=ℂ) a
  let R:=OldRing q A
  let e:=Subalgebra.equivOfEq R g.range (Algebra.adjoin_range_eq_range_aeval ℂ a)
  let f:=e.symm.toAlgHom.comp g.rangeRestrict
  have sur:Function.Surjective f:=e.symm.surjective.comp g.rangeRestrict_surjective
  have gen(i):f (X i)=oldSlot q A i:=Subtype.ext (aeval_X a i)
  have act:f=aeval (oldSlot q A):=MvPolynomial.algHom_ext (fun i=>(gen i).trans (aeval_X _ i).symm)
  have ker:RingHom.ker f.toRingHom≤RingHom.ker (aeval (R:=ℂ) z).toRingHom:=by
    intro P h;apply ideal;apply (old_equations hc hq A P).mp
    change f P=0 at h;rwa [act] at h
  let φ:=AlgHom.liftOfSurjective f sur (aeval (R:=ℂ) z) ker
  exact ⟨φ,fun i=>(congrArg φ (gen i)).symm.trans ((AlgHom.liftOfSurjective_apply f sur _ ker (X i)).trans (aeval_X z i))⟩
end EAC.ResultI.Weighted15.Leaf16
end
