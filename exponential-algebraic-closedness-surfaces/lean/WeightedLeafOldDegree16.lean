module
public import WeightedLeafOldPlace16
public import WeightedLeafFinite16
@[expose] public section
noncomputable section
open Set Matrix Algebra MvPolynomial Cardinal
namespace EAC.ResultI.Weighted15.Leaf16
open Count.HP.Path.Relative StrictCone
variable {n k:ℕ} {K:Type}[Field K][Algebra ℂ K] {V:Set (Point n)} {q:(Point n→ℂ)→ₐ[ℂ]K}
theorem old_degree (hq:Generic V q)(hc:ClosedG V)(A:Rows k n)
    (lo:AtLeast V (EAC.joint A) (k+1))(hi:¬AtLeast V (EAC.joint A) (k+2)):trdeg ℂ (OldRing q A)=(k+1:ℕ):=by
  apply le_antisymm ((trdeg_le_of_injective (OldRing q A).val Subtype.val_injective).trans (slowField_degree hq hc A lo hi).le)
  obtain ⟨j,dom⟩:=lo
  let f(i:Fin (k+1)):Slots n k:=.inl (j i)
  have ind:AlgebraicIndependent ℂ (oldSlot q A∘f):=by
    apply algebraicIndependent_iff.mpr
    intro P zero
    rw [←aeval_rename] at zero
    have vanish:=(old_equations hc hq A _).mp zero
    have val(p:Point n)(i):((signals p∘labels A)∘f) i=EAC.joint A p (j i):=by rcases h:j i with b|b <;> simp [f,h,labels,signals,EAC.joint,raw,character,monMap,coords]
    apply MvPolynomial.funext
    intro c;rw [map_zero]
    apply dom _ (poly_eval _) _ c
    intro p hp;change eval (fun i=>EAC.joint A p (j i)) P=0
    have e:=vanish p hp;rw [reindex_C] at e
    simpa only [←funext (val p)] using e
  simpa only [mk_fin] using ind.cardinalMk_le_trdeg
theorem oldSlot_generates (A:Rows k n):Algebra.adjoin ℂ (range (oldSlot q A))=⊤:=by
  apply top_unique;intro a _
  have h:a.val∈(aeval (R:=ℂ) (reads q A)).range:=by rw [←Algebra.adjoin_range_eq_range_aeval];exact a.property
  obtain ⟨P,eq⟩:=h
  have z:aeval (oldSlot q A) P=a:=Subtype.ext (by change (OldRing q A).val (aeval _ P)=_;rw [comp_aeval_apply];exact eq)
  rw [←z,Algebra.adjoin_range_eq_range_aeval]
  exact ⟨P,rfl⟩
end EAC.ResultI.Weighted15.Leaf16
end
