module
public import ECCountRootPlace16
@[expose] public section
noncomputable section
open Set Algebra AddMonoidAlgebra MvPolynomial
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab
variable {K:Type} [Field K] [Algebra ℂ K] {n k m:ℕ} {V:Set (Point n)} {q:(Point n→ℂ)→ₐ[ℂ]K}

theorem base_place (A:Rows k n)(z:Fin n⊕Fin k→ℂ)
    (eqs:∀P:MvPolynomial (Fin n⊕Fin k) ℂ,aeval (slowTuple q A) P=0→eval z P=0):
    ∃ω:baseRing q A→ₐ[ℂ]ℂ,∀i,ω (ringSlot q A i)=z i:=by
  let a:=slowTuple q A
  let g:=aeval (R:=ℂ) a
  let e:=Subalgebra.equivOfEq (baseRing q A) g.range (Algebra.adjoin_range_eq_range_aeval ℂ a)
  let f:=e.symm.toAlgHom.comp g.rangeRestrict
  have sur:Function.Surjective f:=e.symm.surjective.comp g.rangeRestrict_surjective
  have gen(i):f (X i)=ringSlot q A i:=Subtype.ext (aeval_X a i)
  have ker:RingHom.ker f.toRingHom≤RingHom.ker (aeval (R:=ℂ) z).toRingHom:=by
    intro P h
    exact eqs P (congrArg Subtype.val (show f P=0 from h))
  let φ:=AlgHom.liftOfSurjective f sur (aeval (R:=ℂ) z) ker
  exact ⟨φ,fun i=>(congrArg φ (gen i)).symm.trans ((AlgHom.liftOfSurjective_apply f sur _ ker (X i)).trans (aeval_X z i))⟩

theorem additive_place (hq:Generic V q)(x:Vec n)(hx:x∈addClosure V):
    ∃ω:baseRing q (noneRows n)→ₐ[ℂ]ℂ,∀i,ω (ringSlot q _ (.inl i))=x i:=by
  let h:(Fin n→ℂ)→(Fin n⊕Fin 0→ℂ):=fun z=>Sum.elim z Fin.elim0
  have poly(i):Poly (fun z=>h z i):=by rcases i with j|j;exact Poly.x j;exact j.elim0
  obtain ⟨ω,b⟩:=base_place (q:=q) (noneRows n) (h x) (by
    intro P e
    apply hx _ ((poly_eval P).comp h poly)
    intro p hp
    let f:=fun z:Coord n→ℂ=>eval (h (fun i=>z (.inl i))) P
    apply hq.2 f ((poly_eval P).comp _ (fun i=>by rcases i with j|j;exact Poly.x _;exact j.elim0)) _ p hp
    rw [show (fun z=>f (coords z))=(fun z=>eval (h z.1) P) by rfl,q_eval]
    have he:=congrArg (totalField q).val e
    rw [comp_aeval_apply,map_zero] at he
    convert he using 2
    congr 1
    funext i
    rcases i with j|j; rfl;exact j.elim0)
  exact ⟨ω,fun i=>b (.inl i)⟩

theorem place_after_slow (hq:Generic V q)(hc:ClosedG V)(A:Rows k n)
    (ω:baseRing q (noneRows n)→ₐ[ℂ]ℂ)(y:Vec k)(hy:Torus y)(f:LaurentOver (baseRing q (noneRows n)) k)
    (gen:(fiberIdeal hq hc (noneRows n) A).map (mapRingHom (RowZ k) ω.toRingHom)=
      Ideal.span {mapRingHom _ ω.toRingHom f})
    (root:targetMap _ ω y hy f=0):
    ∃ψ:baseRing q A→ₐ[ℂ]ℂ,(∀i,ψ (ringSlot q A (.inl i))=ω (ringSlot q _ (.inl i))) ∧
       ∀j,ψ (ringSlot q A (.inr j))=y j:=by
  let α:=sourceMap hq hc (noneRows n) A
  obtain ⟨φ,read⟩:=evaluate_cut hq hc (noneRows n) A ω y hy f gen root
  let v:Fin n⊕Fin k→LaurentOver (baseRing q (noneRows n)) k:=
    Sum.elim (fun i=>single 0 (ringSlot q (noneRows n) (.inl i))) (fun j=>single (standardUnit j) 1)
  have coord(i):α (v i)=slowTuple q A i:=by
    rcases i with i|j
    · exact source_base .. 
    · exact source_row ..
  have le:baseRing q A≤α.range:=Algebra.adjoin_le (by rintro _ ⟨i,rfl⟩;exact ⟨v i,coord i⟩)
  let ψ:=φ.comp (Subalgebra.inclusion le)
  have ev(i):ψ (ringSlot q A i)=targetMap _ ω y hy (v i):=by
    have e:Subalgebra.inclusion le (ringSlot q A i)=α.rangeRestrict (v i):=Subtype.ext (coord i).symm
    exact (congrArg φ e).trans (read _)
  exact ⟨ψ,fun i=>(ev (.inl i)).trans (target_base ..),fun j=>(ev (.inr j)).trans (target_row ..)⟩
end EAC.ResultI.Weighted15.Block16
end

