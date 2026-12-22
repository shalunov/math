module
public import ECCountSourcedContact16
public import StrictPhysicalOldMarks16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1300000
open Set Filter Topology Algebra Polynomial MvPolynomial Matrix
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16
variable {K:Type}[Field K][Algebra ℂ K]{n k:ℕ}{V:Set (Point n)}{q:(Point n→ℂ)→ₐ[ℂ]K}
theorem old_of_base (hq:Generic V q)(hc:ClosedG V)(A:Rows k n)(p:Point n)(tor:Torus p.2)
    (ψ:baseRing q A→ₐ[ℂ]ℂ)(raw:∀i,ψ (ringSlot q A i)=EAC.joint A p i):
    ∃η:OldRing q A→ₐ[ℂ]ℂ,∀i,η (oldSlot q A i)=signals p (labels A i):=by
  have mt(i:Slots n k):Matched ψ ((slowField q A).val (reads q A i)) (signals p (labels A i)):=by
    rcases i with (i|j)|(r|b)
    · change Matched ψ (ringSlot q A (.inl i)).val (EAC.joint A p (.inl i));rw [←raw];exact matched_reg ..
    · change Matched ψ (ringSlot q A (.inr j)).val (EAC.joint A p (.inr j));rw [←raw];exact matched_reg ..
    · let v:baseRing q A:=∑i,(r i:baseRing q A)*ringSlot q A (.inl i)
      have va:(slowField q A).val (reads q A (.inr (.inl r)))=v.val:=by
        change (slowField q A).val (∑i,(r i:slowField q A)*slowValue q A (.inl i))=(baseRing q A).val v
        simp only [v,map_sum,map_mul,map_intCast];rfl
      have vb:ψ v=lin r p.1:=by simp only [v,map_sum,map_mul,map_intCast,raw];rfl
      change Matched ψ _ (lin r p.1);rw [va,←vb];exact matched_reg ..
    · let C:Rows 1 k:=fun _=>b
      have ch:chi (rowProd b A) p.2=∏i,(monMap A p.2 i)^(b i):=congrFun (mon_comp C A tor) 0
      change Matched ψ ((slowField q A).val (∏j,slowValue q A (.inr j)^b j)) (chi (rowProd b A) p.2)
      rw [map_prod,ch];simp only [map_zpow₀]
      apply matched_prod;intro j
      have e:ψ (ringSlot q A (.inr j))=monMap A p.2 j:=raw _
      apply Matched.zpow ψ (genericMon_ne hq hc _) (mon_torus A tor j);rw [←e];exact matched_reg ψ (ringSlot q A (.inr j))
  apply old_place hc hq A
  intro P h
  have eq:aeval (oldSlot q A) P=0:=(old_equations hc hq A P).mpr h
  have va:aeval (fun i=>(slowField q A).val (reads q A i)) P=0:=by
    let φ:OldRing q A→ₐ[ℂ]totalField q:=(slowField q A).val.comp (OldRing q A).val
    have m:=congrArg φ eq
    rwa [comp_aeval_apply,map_zero] at m
  rw [aeval_eq_eval];exact Matched.of_zero ψ (matched_eval ψ mt P) va
theorem printed_old_place (hq:Generic V q)(hc:ClosedG V)(A:Rows k n)
    {F:LaurentRing (slowField q (noneRows n)) k}(L:PhysicalGenerator hq hc (noneRows n) A F)
    (p:Point n)(tor:Torus p.2)(add:p.1∈addClosure V)(good:L.live p)(hit:L.vanishes p):
    ∃η:OldRing q A→ₐ[ℂ]ℂ,∀i,η (oldSlot q A i)=signals p (labels A i):=by
  obtain ⟨φ,old⟩:=additive_place hq p.1 add
  have agree(i):φ (ringSlot q _ i)=EAC.joint (noneRows n) p i:=by rcases i with i|i;exact old i;exact i.elim0
  obtain ⟨ip,rp⟩:=L.cut_on_place φ p tor agree good hit
  obtain ⟨ψ,x,y⟩:=place_after_slow hq hc A φ (monMap A p.2) (mon_torus A tor) L.eqn ip rp
  apply old_of_base hq hc A p tor ψ;intro i
  rcases i with i|j
  · exact (x i).trans (old i)
  · exact y j
end EAC.ResultI.Weighted15.Block16
end
