module
public import ECCountFastRoot16
@[expose] public section
noncomputable section
open Set Algebra AddMonoidAlgebra MvPolynomial
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab
variable {K:Type} [Field K] [Algebra ℂ K] {n k m:ℕ} {V:Set (Point n)} {q:(Point n→ℂ)→ₐ[ℂ]K}

theorem slot_poly (A:Rows k n)(a:baseRing q A):∃P:MvPolynomial (Fin n⊕Fin k) ℂ,aeval (slowTuple q A) P=a.val:=by
  have mem:=a.property
  have inc:baseRing q A≤(aeval (R:=ℂ) (slowTuple q A)).range:=(Algebra.adjoin_range_eq_range_aeval ℂ (slowTuple q A)).le
  exact inc mem
def slotPoly (A:Rows k n)(a:baseRing q A):MvPolynomial (Fin n⊕Fin k) ℂ:=(slot_poly A a).choose
theorem slotPoly_read (A:Rows k n)(φ:baseRing q A→ₐ[ℂ]ℂ)(p:Point n)
    (hp:∀i,φ (ringSlot q A i)=EAC.joint A p i)(a:baseRing q A):
    eval (EAC.joint A p) (slotPoly A a)=φ a:=by
  have eq:aeval (ringSlot q A) (slotPoly A a)=a:=by
    apply Subtype.ext
    change (baseRing q A).val (aeval _ _)=_
    rw [comp_aeval_apply]
    exact (slot_poly A a).choose_spec
  have h:=congrArg φ eq
  rwa [comp_aeval_apply,show (fun i=>φ (ringSlot q A i))=EAC.joint A p from funext hp] at h

/-- A finite Laurent polynomial with explicit polynomial coefficients on the
earlier rows. This function is defined on physical points; it is not
evaluated through a presumed place on the generic coefficient field. -/
def physicalCut (A:Rows k n)(C:Rows m n)(f:LaurentOver (baseRing q A) m)(p:Point n):ℂ:=
  ∑a∈f.coeff.support,eval (EAC.joint A p) (slotPoly A (f.coeff a))*chi a (monMap C p.2)

theorem physicalCut_read (A:Rows k n)(C:Rows m n)(f:LaurentOver (baseRing q A) m)
    (φ:baseRing q A→ₐ[ℂ]ℂ)(p:Point n)(tor:Torus p.2)(hp:∀i,φ (ringSlot q A i)=EAC.joint A p i):
    targetMap A φ (monMap C p.2) (mon_torus C tor) f=physicalCut A C f p:=by
  let y:=monMap C p.2
  let β:=targetMap A φ y (mon_torus C tor)
  have ev (a:Row m)(c:baseRing q A):β (single a c)=φ c*chi a y:=by
    change Leaf16.leg y _ (mapRingHom (RowZ m) φ.toRingHom (single a c))=_
    rw [mapRingHom_single]
    change AddMonoidAlgebra.lift _ _ _ _ (single a _)=_
    rw [lift_single]
    rfl
  have e:=congrArg β (sum_coeff_single f)
  change β (∑a∈f.coeff.support,single a (f.coeff a))=β f at e
  rw [map_sum] at e
  change β f=_
  rw [←e,physicalCut]
  exact Finset.sum_congr rfl (fun a _=>by rw [ev,slotPoly_read A φ p hp])

theorem physical_nonzero (hq:Generic V q)(hc:ClosedG V)(A:Rows k n)(d:baseRing q A)(nd:d≠0):
    ∃p∈V,eval (EAC.joint A p) (slotPoly A d)≠0:=by
  by_contra! hz
  let P:=slotPoly A d
  have e:=hq.1 _ hz
  rw [q_eval] at e
  have co:(fun i=>q (fun p=>EAC.joint A p i))=(fun i=>(totalField q).val (slowTuple q A i)):=funext fun i=>(slowTuple_val hq hc A i).symm
  rw [co,←comp_aeval_apply,(show aeval (slowTuple q A) (slotPoly A d)=d.val from (slot_poly A d).choose_spec)] at e
  exact nd (Subtype.ext ((totalField q).val.injective (by simpa using e)))

end EAC.ResultI.Weighted15.Block16
end

