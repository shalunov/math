module
public import ECCountSourcePair16
@[expose] public section
noncomputable section
open Set Algebra AddMonoidAlgebra MvPolynomial
open scoped Classical IntermediateField.algebraAdjoinAdjoin
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16
variable {K:Type}[Field K][Algebra ℂ K]{n k m:ℕ}{V:Set (Point n)}{q:(Point n→ℂ)→ₐ[ℂ]K}
def oldCoords (q:(Point n→ℂ)→ₐ[ℂ]K)(A:Rows k n)(B:Rows n k)(D:Rows n m): Coord n→LaurentOver (OldRing q A) m:=
  Sum.elim (fun j=>single 0 (baseX q A j)) (fun j=>single (D j) (oldPair q A B (.inr j)))
def regularGuard (q:(Point n→ℂ)→ₐ[ℂ]K)(A:Rows k n)(B:Rows n k)(D:Rows n m)(p:MvPolynomial (Coord n) ℂ):LaurentOver (OldRing q A) m:=
  aeval (oldCoords q A B D) p
theorem regularGuard_generic (A:Rows k n)(B:Rows n k)(D:Rows n m)(p:MvPolynomial (Coord n) ℂ):
    mapAlgHom (RowZ m) (OldRing q A).val (regularGuard q A B D p)=aeval (inverseCoordinates q A B D) p:=by
  unfold regularGuard;rw [comp_aeval_apply];congr 2
  funext j;cases j <;> change mapAlgHom _ _ (single _ _)=_ <;> rw [mapAlgHom_single] <;> rfl
def oldLaurent (A:Rows k n)(φ:OldRing q A→ₐ[ℂ]ℂ)(v:Vec m)(hv:Torus v):LaurentOver (OldRing q A) m→ₐ[ℂ]ℂ:=
  (leg v hv).comp (mapAlgHom (RowZ m) φ)
theorem oldLaurent_single (A:Rows k n)(φ:OldRing q A→ₐ[ℂ]ℂ)(v:Vec m)(hv:Torus v)(a:Row m)(c:OldRing q A):
    oldLaurent A φ v hv (single a c)=φ c*chi a v:=by
    change leg _ _ (mapRingHom _ φ.toRingHom (single a c))=_
    rw [mapRingHom_single];change AddMonoidAlgebra.lift _ _ _ _ (single a _)=_
    rw [lift_single];rfl
theorem regularGuard_read (hq:Generic V q)(hc:ClosedG V)(A:Rows k n)(B:Rows n k)(C:Rows m n)(D:Rows n m)
    (split:B*A+D*C=1)(p:MvPolynomial (Coord n) ℂ)(z:Point n)(tor:Torus z.2)(φ:OldRing q A→ₐ[ℂ]ℂ)
    (x:∀i,φ (baseX q A i)=z.1 i)(y:∀i,φ (mulRead q A i)=monMap A z.2 i):
    oldLaurent A φ (monMap C z.2) (mon_torus C tor) (regularGuard q A B D p)=eval (coords z) p:=by
  unfold regularGuard;rw [comp_aeval_apply]
  change eval _ p=eval _ p;congr 2;funext j
  rcases j with i|i
  · change oldLaurent A φ (monMap C z.2) (mon_torus C tor) (single 0 (baseX q A i))=_
    rw [oldLaurent_single,x];simp [chi,coords]
  · change oldLaurent A φ (monMap C z.2) (mon_torus C tor) (single (D i) (oldPair q A B (.inr i)))=z.2 i
    have nz(j):φ (mulRead q A j)≠0:=y j ▸ mon_torus A tor j
    rw [oldLaurent_single,old_scale hq hc A B i φ nz]
    simp only [y]
    change (monMap B (monMap A z.2) * monMap D (monMap C z.2)) i=_
    rw [←mon_comp B A tor,←mon_comp D C tor,←mon_plus _ _ tor,split,mon_one]
end EAC.ResultI.Weighted15.Block16
end
