module
public import ECCountFastCoefficientRead16
public import ECCountSeparatedParameters16
@[expose] public section
noncomputable section
open Set Algebra MvPolynomial
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Leaf16 Return14 Normal14
variable {K:Type}[Field K][Algebra ℂ K]{n k:ℕ}{q:(Point n→ℂ)→ₐ[ℂ]K}{V:Set (Point n)}
def addSlot (q:(Point n→ℂ)→ₐ[ℂ]K)(A:Rows k n)(j:Fin n):OldRing q A:=oldSlot q A (.inl (.inl j))
theorem additive_old_ker (hq:Generic V q)(A:Rows k n)(P:MvPolynomial (Fin n) ℂ):
    P∈coordIdeal (addClosure V) ↔ aeval (addSlot q A) P=0:=by
  let g:OldRing q A→ₐ[ℂ]K:=(oldFieldIn q A).comp (OldRing q A).val
  have eq:g (aeval (addSlot q A) P)=q (fun v=>eval v.1 P):=by rw [comp_aeval_apply,q_eval];rfl
  have inj:Function.Injective g:=(oldFieldIn q A).injective.comp Subtype.val_injective
  constructor
  · intro van;apply inj;rw [eq,map_zero];apply hq.1;intro v hv
    exact van v.1 (fun f _ h=>h v hv)
  · intro z x hx;apply hx _ (poly_eval P)
    have h:q (fun v=>eval v.1 P)=0:=eq.symm.trans (by rw [z,map_zero])
    let f:=fun c:Coord n→ℂ=>eval (fun j=>c (.inl j)) P
    exact hq.2 f ((poly_eval P).comp _ (fun i=>Poly.x _)) h
def addToOld (hq:Generic V q)(A:Rows k n):CoordRing (addClosure V)→ₐ[ℂ]OldRing q A:=
  Ideal.Quotient.liftₐ _ (aeval (addSlot q A)) (fun P h=>(additive_old_ker hq A P).mp h)
theorem addToOld_injective (hq:Generic V q)(A:Rows k n):Function.Injective (addToOld hq A):=by
  apply (injective_iff_map_eq_zero _).mpr
  rintro z;obtain ⟨P,rfl⟩:=Ideal.Quotient.mk_surjective z
  intro k;exact Ideal.Quotient.eq_zero_iff_mem.mpr ((additive_old_ker hq A P).mpr k)
@[simp] theorem addToOld_var (hq:Generic V q)(A:Rows k n)(i:Fin n):
    addToOld hq A (variableAt (addClosure V) i)=addSlot q A i:=aeval_X _ _
theorem addToOld_at (hq:Generic V q)(A:Rows k n)(φ:OldRing q A→ₐ[ℂ]ℂ)(x:Vec n)(hx:x∈addClosure V)
    (read:∀j,φ (addSlot q A j)=x j)(b:CoordRing (addClosure V)):
    φ (addToOld hq A b)=atPoint _ x hx b:=by
  obtain ⟨P,rfl⟩:=Ideal.Quotient.mk_surjective b
  change φ (aeval (addSlot q A) P)=aeval x P
  rw [comp_aeval_apply,show (fun j=>φ (addSlot q A j))=x from funext read]
end EAC.ResultI.Weighted15.Block16
end
