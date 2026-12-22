module
public import ECCountPhysicalGuardRead16
@[expose] public section
noncomputable section
open Set Algebra AddMonoidAlgebra MvPolynomial
open scoped Classical IntermediateField.algebraAdjoinAdjoin
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16
variable {K:Type}[Field K][Algebra ℂ K]{k n m:ℕ}{q:(Point n→ℂ)→ₐ[ℂ]K}
def asOld (q:(Point n→ℂ)→ₐ[ℂ]K)(A:Rows k n):baseRing q A→ₐ[ℂ]OldRing q A:=
  (IsScalarTower.toAlgHom ℂ (baseRing q A) (slowField q A)).codRestrict (OldRing q A) (by
    intro c
    let u:OldRing q A:=aeval (fun i:Fin n⊕Fin k=>oldSlot q A (.inl i)) (slotPoly A c)
    have eq:(OldRing q A).val u=algebraMap (baseRing q A) (slowField q A) c:=by
      apply (slowField q A).val.injective
      change (slowField q A).val ((OldRing q A).val u)=c.val
      dsimp only [u];rw [comp_aeval_apply,comp_aeval_apply]
      exact (slot_poly A c).choose_spec
    exact eq ▸ u.property)
def regularFast (q:(Point n→ℂ)→ₐ[ℂ]K)(A:Rows k n)(f:LaurentOver (baseRing q A) m):LaurentOver (OldRing q A) m:=
  mapAlgHom (RowZ m) (asOld q A) f
theorem regularFast_generic (A:Rows k n)(f:LaurentOver (baseRing q A) m):
    mapAlgHom (RowZ m) (OldRing q A).val (regularFast q A f)=includeCoeffs q A m f:=by ext a;rfl
theorem regularFast_read (A:Rows k n)(C:Rows m n)(f:LaurentOver (baseRing q A) m)
    (p:Point n)(tor:Torus p.2)(φ:OldRing q A→ₐ[ℂ]ℂ)
    (base:∀i,φ (oldSlot q A (.inl i))=EAC.joint A p i):
    oldLaurent A φ (monMap C p.2) (mon_torus C tor) (regularFast q A f)=physicalCut A C f p:=by
  let ψ:=φ.comp (asOld q A)
  have exacts(i):ψ (ringSlot q A i)=EAC.joint A p i:=by apply base
  rw [←physicalCut_read A C f ψ p tor exacts]
  change leg _ _ (mapAlgHom (RowZ m) φ (mapAlgHom _ (asOld q A) f))=leg _ _ (mapAlgHom (RowZ m) ψ f)
  congr 1
  apply AddMonoidAlgebra.coeff_injective;apply Finsupp.ext;intro a;rfl
theorem leafChange_regular (A:Rows k n)(B:DifferentialLeaf (OldRing q A))
    (e:FractionRing (OldRing q A)≃ₐ[ℂ]slowField q A)(comm:∀c:OldRing q A,e (fracIn c)=c.val)
    (f:LaurentOver (OldRing q A) m):
    leafChange B e (mapAlgHom (RowZ m) (OldRing q A).val f)=mapAlgHom (RowZ m) (Leaf16.Spread.embedOld B) f:=by
  apply AddMonoidAlgebra.coeff_injective;apply Finsupp.ext;intro a
  change B.coeff (e.symm (f.coeff a).val)=B.coeff (fracIn (f.coeff a))
  rw [←comm,e.symm_apply_apply]
end EAC.ResultI.Weighted15.Block16
end
