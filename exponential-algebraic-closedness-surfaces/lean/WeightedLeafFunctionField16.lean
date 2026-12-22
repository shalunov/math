module
public import WeightedLeafFaithful16
public import WeightedLeafProducts16
@[expose] public section
noncomputable section
open Set Matrix Algebra MvPolynomial Cardinal
namespace EAC.ResultI.Weighted15.Leaf16
open Count.HP.Path.Relative StrictCone
variable {n k b:ℕ} {K:Type}[Field K][Algebra ℂ K] {V:Set (Point n)} {q:(Point n→ℂ)→ₐ[ℂ]K}
def rowSlot (q:(Point n→ℂ)→ₐ[ℂ]K)(A:Rows k n)(r:Row n):OldRing q A:=oldSlot q A (.inr (.inl r))
theorem old_row_nonconstant (hq:Generic V q)(sf:Surface V)(A:Rows k n)(r:Row n)(rn:r≠0)(c:ℂ):
    rowSlot q A r≠algebraMap ℂ _ c:=by
  intro eq
  let φ:OldRing q A→ₐ[ℂ]K:=(oldFieldIn q A).comp (OldRing q A).val
  have e:=congrArg φ eq
  rw [AlgHom.commutes] at e
  change oldFieldIn q A (reads q A (.inr (.inl r)))=_ at e
  rw [read_exact sf.1.1 hq A] at e
  let P:MvPolynomial (Slots n k) ℂ:=X (.inr (.inl r))-C c
  have zero:aeval (values q∘labels A) P=0:=by
    simp only [P,map_sub,aeval_X,Function.comp_apply,aeval_C,e,sub_self]
  obtain ⟨p,hp,ne⟩:=(sf.1.2.2.1 r rn c).1
  have actual:=(signal_equations sf.1.1 hq (labels A) P).mp zero p hp
  change eval (signals p∘labels A) P=0 at actual
  have vv:(signals p∘labels A) (.inr (.inl r))=lin r p.1:=rfl
  simp only [P,map_sub,eval_X,eval_C,vv] at actual
  exact ne (sub_eq_zero.mp actual)
theorem row_slot_sum (A:Rows k n)(U:Rows b n)(r:Row b):
    rowSlot q A (rowProd r U)=∑i,(r i:OldRing q A)*rowSlot q A (U i):=by
  apply Subtype.ext
  change (∑l,(rowProd r U l:slowField q A)*slowValue q A (.inl l))=(OldRing q A).val _
  rw [map_sum];simp only [rowProd,map_mul,map_intCast,Int.cast_sum,Int.cast_mul,Finset.sum_mul]
  rw [Finset.sum_comm];exact Finset.sum_congr rfl (fun j _=>by change _=(r j:slowField q A)*(∑l:Fin n,(U j l:slowField q A)*slowValue q A (.inl l));rw [Finset.mul_sum];simp only [mul_assoc])
theorem rows_mod_constants (hq:Generic V q)(sf:Surface V)(A:Rows k n)(U:Rows b n)(rank:Indep U)
    (φ:OldRing q A→ₐ[ℂ]Mero.M)(inj:Function.Injective φ)(r:Row b)
    (h:Mero.D (∑i,(r i:Mero.M)* φ (rowSlot q A (U i)))=0):r=0:=by
  obtain ⟨c,eq⟩:=(Mero.constants_exact _).mp h
  have e:φ (rowSlot q A (rowProd r U))=algebraMap ℂ Mero.M c:=by
    rw [row_slot_sum,map_sum];simpa only [map_mul,map_intCast] using eq
  have kill:=inj (e.trans (φ.commutes c).symm)
  have zero:rowProd r U=0:=by by_contra nr;exact old_row_nonconstant hq sf A _ nr c kill
  ext j
  obtain ⟨a,ha⟩:=rank (Pi.single j 1)
  let N:Rows 1 b:=fun _=>r
  have ev:=congrFun (add_comp N U a) 0
  change lin (rowProd r U) a=lin r (addMap U a) at ev
  rw [zero,ha] at ev;simp [lin,Pi.single_apply,Finset.sum_ite_eq',mul_ite] at ev
  change r j=0;exact_mod_cast ev.symm
theorem func_field_image {R E:Type}[CommRing R][IsDomain R][Algebra ℂ R][Field E][Algebra ℂ E]
    (φ:R→ₐ[ℂ]E)(inj:Function.Injective φ):
    ∃L:IntermediateField ℂ E, trdeg ℂ L=trdeg ℂ R ∧ ∀x:R,φ x∈L:=by
  let T:=FractionRing R
  let f:T→ₐ[ℂ]E:=IsFractionRing.liftAlgHom inj
  refine ⟨f.fieldRange,?_,?_⟩
  · have z:trdeg R T=0:=trdeg_eq_zero_iff.mpr (IsLocalization.isAlgebraic (S:=T) (nonZeroDivisors R))
    have eq:=trdeg_add_eq ℂ R (A:=T)
    rw [z,add_zero] at eq
    exact f.equivFieldRange.trdeg_eq.symm.trans eq.symm
  · intro x;exact ⟨algebraMap R T x,IsFractionRing.lift_algebraMap (K:=T) (g:=φ.toRingHom) inj x⟩
end EAC.ResultI.Weighted15.Leaf16
end
