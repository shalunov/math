module
public import WeightedLeafFieldModel16
public import WeightedLeafOldRing16
@[expose] public section
noncomputable section
open Set Algebra
namespace EAC.ResultI.Weighted15.Leaf16
open Count.HP.Path.Relative
variable {n k:ℕ} {K:Type}[Field K][Algebra ℂ K] (q:(Point n→ℂ)→ₐ[ℂ]K)(A:Rows k n)
def fracIn {R:Type}[CommRing R][IsDomain R](c:R):FractionRing R:=algebraMap R (FractionRing R) c
theorem frac_is_field {R E:Type}[CommRing R][IsDomain R][Algebra ℂ R][Field E][Algebra ℂ E]
    (φ:R→ₐ[ℂ]E)(inj:Function.Injective φ)(gen:∀T:IntermediateField ℂ E,(∀r:R,φ r∈T)→∀x:E,x∈T):
    ∃e:FractionRing R ≃ₐ[ℂ] E,∀c:R,e (fracIn c)=φ c:=by
  let f:FractionRing R→ₐ[ℂ]E:=IsFractionRing.liftAlgHom inj
  have rd(c:R):f (fracIn c)=φ c:=IsFractionRing.lift_algebraMap (K:=FractionRing R) (g:=φ.toRingHom) inj c
  exact ⟨AlgEquiv.ofBijective f ⟨f.injective,gen f.fieldRange (fun c=>⟨fracIn c,rd c⟩)⟩,rd⟩
theorem fraction_is_original:
    ∃e:FractionRing (OldRing q A) ≃ₐ[ℂ] slowField q A,∀c:OldRing q A,e (fracIn c)=c.val:=by
  apply frac_is_field (OldRing q A).val Subtype.val_injective
  intro T incl x
  let S:=T.map (slowField q A).val
  have cap:slowField q A≤S:=by
    apply IntermediateField.adjoin_le_iff.mpr;rintro _ ⟨j,rfl⟩
    refine ⟨slowValue q A j,incl (oldSlot q A (.inl j)),rfl⟩
  obtain ⟨w,hw,eq⟩:=cap x.property
  exact (show w=x from Subtype.ext eq) ▸ hw
end EAC.ResultI.Weighted15.Leaf16
end
