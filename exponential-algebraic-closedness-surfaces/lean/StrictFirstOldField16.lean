module
public import ECCountOldCoefficientBasis16
public import WeightedLeafCurve16
public import WeightedLeafOriginalField16
public import WeightedLeafClockNatural16
@[expose] public section
noncomputable section
open Set Algebra MvPolynomial
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Return14 Normal14 Phase15 Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16 StrictCone StrictCone.Freeze15
variable {K:Type}[Field K][Algebra ℂ K]{n:ℕ}{q:(Point n→ℂ)→ₐ[ℂ]K}{V:Set (Point n)}
theorem additive_field_equiv (hq:Generic V q)(pr:ClosedPrime (addClosure V)):
    let S:=addClosure V
    letI:(coordIdeal S).IsPrime:=coordPrime S pr
    ∃e:CF (CoordRing S)≃ₐ[ℂ]slowField q (noneRows n),
      ∀a:CoordRing S,e (fracIn a)=(addToOld hq (noneRows n) a).val:=by
  let S:=addClosure V
  letI:(coordIdeal S).IsPrime:=coordPrime S pr
  let B:=noneRows n
  let φ:CoordRing S→ₐ[ℂ]slowField q B:=(OldRing q B).val.comp (addToOld hq B)
  apply frac_is_field φ (Subtype.val_injective.comp (addToOld_injective hq B))
  intro T incl x
  let U:=T.map (slowField q B).val
  have cover:slowField q B≤U:=by
    apply IntermediateField.adjoin_le_iff.mpr;rintro _ ⟨j,rfl⟩
    rcases j with i|e
    · refine ⟨φ (variableAt S i),incl _,?_⟩
      change (((addToOld hq B (variableAt _ i)).val:slowField q B):totalField q)=_
      rw [addToOld_var];rfl
    · exact e.elim0
  obtain ⟨u,ut,eq⟩:=cover x.property
  exact (show u=x from Subtype.ext eq) ▸ ut
end EAC.ResultI.Weighted15.Block16
end

