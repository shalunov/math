import IUGregoryWFRankCollection
import IUGregoryNativeRawCollectionStock
import IUGregoryRawInternalUnionStock
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Basic

open Set Function
open scoped Classical

universe u v
namespace InvariantsUniversality.GregoryFragment

section NativeClosure
variable {D : Type u} {R : D→D→Prop}

/-- Actual pair formation remains in the accessible part: all three
Kuratowski wrapper nodes are proved accessible from their members. -/
theorem wfPart_has_internal_pair
    (pair : ∀ x y,∃ p,ModelsSetPair R p x y) (x y : WFPart R) :
    ∃ b,ModelsSetPair (wfRel R) b x y := by
  obtain ⟨p,s,t,hs,ht,hp⟩ := pair x.val y.val
  have hs' : Acc R s := .intro s (fun i hi=>((hs i).mp hi).symm ▸ x.property)
  have ht' : Acc R t := .intro t (fun i hi=>((ht i).mp hi).elim
    (fun e=>e.symm ▸ x.property) (fun e=>e.symm ▸ y.property))
  have hp' : Acc R p := .intro p (fun i hi=>((hp i).mp hi).elim
    (fun e=>e.symm ▸ hs') (fun e=>e.symm ▸ ht'))
  refine ⟨⟨p,hp'⟩,⟨s,hs'⟩,⟨t,ht'⟩,?_,?_,?_⟩
  · intro i
    exact (hs i.val).trans ⟨Subtype.ext,congrArg Subtype.val⟩
  · intro i
    exact (ht i.val).trans (or_congr ⟨Subtype.ext,congrArg Subtype.val⟩ ⟨Subtype.ext,congrArg Subtype.val⟩)
  · intro i
    exact (hp i.val).trans (or_congr ⟨fun e=>Subtype.ext e,congrArg Subtype.val⟩ ⟨fun e=>Subtype.ext e,congrArg Subtype.val⟩)

/-- Union is not an arbitrary ambient witness: descend twice through
the original well-founded argument to reach every actual member. -/
theorem wfPart_has_internal_union (union : HasInternalUnion R) :
    HasInternalUnion (wfRel R) := by
  intro a
  obtain ⟨u,hu⟩ := union a.val
  have hAcc : Acc R u := .intro u (fun z hz=>by
    obtain ⟨x,hx,hz⟩ := (hu z).mp hz
    exact (a.property.inv hx).inv hz)
  refine ⟨⟨u,hAcc⟩,fun z=>?_⟩
  exact ⟨fun h=>by
    obtain ⟨x,hx,hz⟩ := (hu z.val).mp h
    exact ⟨⟨x,a.property.inv hx⟩,hx,hz⟩,
    fun ⟨x,hx,hz⟩=>(hu z.val).mpr ⟨x.val,hx,hz⟩⟩

theorem wfPart_separates_bounded (sep : SeparatesBoundedPredicates R) :
    SeparatesBoundedPredicates (wfRel R) := by
  intro n q s a
  obtain ⟨u,hu⟩ := sep n q (Subtype.val∘s) a.val
  have hAcc : Acc R u := .intro u (fun z hz=>a.property.inv ((hu z).mp hz).1)
  refine ⟨⟨u,hAcc⟩,fun z=>?_⟩
  have e : Subtype.val∘Fin.snoc s z=Fin.snoc (Subtype.val∘s) z.val := by
    funext i
    refine Fin.lastCases ?_ (fun _=>?_) i <;> simp [Function.comp_apply]
  have h := q.wfPart_absolute R (Fin.snoc s z)
  rw [e] at h
  exact (hu z.val).trans (and_congr Iff.rfl h.symm)

/-- The ambient structure is allowed to be ill-founded. Its ambient
rank order is allowed to be ill-founded as well. The only collection
requested there is the concrete least-rank predicate for each literal
bounded formula and fixed tuple of original parameters. -/
def RawCollectsBoundedRankMin {A : Type v} [LinearOrder A] (rk : D→A) (R : D→D→Prop) : Prop :=
  ∀ n (q : DeltaFormula (n+2)) (s : Fin n→D),
    CollectsStrongly R (rankMinimum rk (fun x y=>q.realize R (Fin.append s ![x,y])))

theorem wfPart_collects_bounded {A : Type v} [LinearOrder A] (rk : D→A)
    (up : ∀ x y,R x y → rk x<rk y)
    (cofinal : ∀ y a,a<rk y → ∃ x,R x y ∧ a≤rk x)
    (coll : RawCollectsBoundedRankMin rk R) :
    CollectsBoundedOverTuple (wfRel R) := by
  intro n q s a h
  let Q (x y : D) := q.realize R (Fin.append (Subtype.val∘s) ![x,y])
  have read (x y : WFPart R) : q.realize (wfRel R) (Fin.append s ![x,y]) ↔ Q x.val y.val := by
    have e : Subtype.val∘Fin.append s ![x,y]=Fin.append (Subtype.val∘s) ![x.val,y.val] := by
      funext i
      refine Fin.addCases (fun j=>?_) (fun j=>?_) i
      · simp [Function.comp_apply,Fin.append_left]
      · fin_cases j <;> simp [Function.comp_apply,Fin.append_right]
    change _ ↔ q.realize R (Fin.append (Subtype.val∘s) ![x.val,y.val])
    rw [←e]
    exact q.wfPart_absolute R _
  have existsWF (x : D) (hx : R x a.val) : ∃ y,Acc R y ∧ Q x y := by
    obtain ⟨y,hy⟩ := h ⟨x,a.property.inv hx⟩ hx
    exact ⟨y.val,y.property,(read ⟨x,a.property.inv hx⟩ y).mp hy⟩
  obtain ⟨u,hu⟩ := wfPart_collection_from_raw_strongCollection R rk up cofinal Q
    (coll n q (Subtype.val∘s)) a existsWF
  refine ⟨u,fun x hx=>?_⟩
  obtain ⟨y,hy,hQ⟩ := hu x hx
  exact ⟨y,hy,(read x y).mpr hQ⟩

end NativeClosure
end InvariantsUniversality.GregoryFragment
