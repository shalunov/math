import IUGregoryActualRawFiniteBijection
import IUGregoryActualRawPairRowExtensionality
import Mathlib.Data.Fintype.EquivFin

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

/-- The old arithmetic is expressed by a finite target roster:
one square and two tagged linear summands. The second linear
summand is physically empty in the strict-input branch. -/
abbrev RawSquareLinearSlots {D : Type u} (R : D→D→Prop) (s a b : D) :=
  (RawFiniteMembers R s × RawFiniteMembers R s) ⊕
    (RawFiniteMembers R a ⊕ RawFiniteMembers R b)

def RawSquareLinearPack {D : Type u} (R : D→D→Prop) {s a b : D} (z o t : D) :
    RawSquareLinearSlots R s a b → D → Prop
  | .inl (x,y), v => ∃ p, ModelsSetPair R p x.val y.val ∧ ModelsSetPair R v z p
  | .inr (.inl x), v => ModelsSetPair R v o x.val
  | .inr (.inr y), v => ModelsSetPair R v t y.val

structure RawSquareLinearRoster {D : Type u} (R : D→D→Prop)
    (s a b z o t bag : D) : Prop where
  rows : ∀ v, R v bag → ∃ c : RawSquareLinearSlots R s a b, RawSquareLinearPack R z o t c v
  all : ∀ c : RawSquareLinearSlots R s a b, ∃ v, R v bag ∧ RawSquareLinearPack R z o t c v

namespace RawSquareLinearPack

variable {D : Type u} {R : D→D→Prop} {s a b z o t v w : D}

theorem value_unique (ext : ∀ x y,(∀ u,R u x ↔ R u y)→x=y)
    {c : RawSquareLinearSlots R s a b}
    (h : RawSquareLinearPack R z o t c v) (k : RawSquareLinearPack R z o t c w) :
    v=w := by
  rcases c with ⟨x,y⟩ | (x | y)
  · obtain ⟨p,hp,hv⟩ := h
    obtain ⟨q,hq,hw⟩ := k
    have eq := hp.gammaPrefix_same_row ext hq
    subst q
    exact hv.gammaPrefix_same_row ext hw
  · exact ModelsSetPair.gammaPrefix_same_row ext h k
  · exact ModelsSetPair.gammaPrefix_same_row ext h k

theorem slots_unique (hzo : z≠o) (hzt : z≠t) (hot : o≠t)
    {c d : RawSquareLinearSlots R s a b}
    (h : RawSquareLinearPack R z o t c v) (k : RawSquareLinearPack R z o t d v) :
    c=d := by
  rcases c with ⟨x,y⟩ | (x | y)
  · obtain ⟨p,hp,hv⟩ := h
    rcases d with ⟨x',y'⟩ | (x' | y')
    · obtain ⟨q,hq,hw⟩ := k
      have eq := (hv.components_unique hw).2
      subst q
      have same := hp.components_unique hq
      exact congrArg Sum.inl (Prod.ext (Subtype.ext same.1) (Subtype.ext same.2))
    · exact (hzo (hv.components_unique k).1).elim
    · exact (hzt (hv.components_unique k).1).elim
  · rcases d with ⟨x',y'⟩ | (x' | y')
    · obtain ⟨_,_,hv⟩ := k
      exact (hzo (hv.components_unique h).1).elim
    · exact congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext (ModelsSetPair.components_unique h k).2)
    · exact (hot (ModelsSetPair.components_unique h k).1).elim
  · rcases d with ⟨x',y'⟩ | (x' | y')
    · obtain ⟨_,_,hv⟩ := k
      exact (hzt (hv.components_unique h).1).elim
    · exact (hot (ModelsSetPair.components_unique k h).1).elim
    · exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext (ModelsSetPair.components_unique h k).2)

theorem exists_physical (pair : ∀ x y,∃ p,ModelsSetPair R p x y)
    (c : RawSquareLinearSlots R s a b) : ∃ v,RawSquareLinearPack R z o t c v := by
  rcases c with ⟨x,y⟩ | (x | y)
  · obtain ⟨p,hp⟩ := pair x.val y.val
    obtain ⟨v,hv⟩ := pair z p
    exact ⟨v,p,hp,hv⟩
  · exact pair o x.val
  · exact pair t y.val

end RawSquareLinearPack

namespace RawSquareLinearRoster

variable {D : Type u} {R : D→D→Prop} {s a b z o t bag : D}

noncomputable def equiv (h : RawSquareLinearRoster R s a b z o t bag)
    (ext : ∀ x y,(∀ u,R u x ↔ R u y)→x=y) (hzo : z≠o) (hzt : z≠t) (hot : o≠t) :
    RawSquareLinearSlots R s a b ≃ RawFiniteMembers R bag := by
  classical
  let f (c : RawSquareLinearSlots R s a b) : RawFiniteMembers R bag :=
    ⟨(h.all c).choose,(h.all c).choose_spec.1⟩
  have reads (c : RawSquareLinearSlots R s a b) : RawSquareLinearPack R z o t c (f c).val :=
    (h.all c).choose_spec.2
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro c d eq
    apply RawSquareLinearPack.slots_unique hzo hzt hot (reads c)
    rw [eq]
    exact reads d
  · intro v
    obtain ⟨c,hc⟩ := h.rows v.val v.property
    exact ⟨c,Subtype.ext (RawSquareLinearPack.value_unique ext (reads c) hc)⟩

theorem exists_physical [Fintype (RawSquareLinearSlots R s a b)]
    (empty : D) (hEmpty : ∀ x,¬R x empty) (ins : HasInternalInsert R)
    (pair : ∀ x y,∃ p,ModelsSetPair R p x y) :
    ∃ bag,RawSquareLinearRoster R s a b z o t bag := by
  classical
  let J := RawSquareLinearSlots R s a b
  let e := Fintype.equivFin J
  have hex (c : J) : ∃ v,RawSquareLinearPack R z o t c v :=
    RawSquareLinearPack.exists_physical pair c
  let val (c : J) := (hex c).choose
  have spec (c : J) : RawSquareLinearPack R z o t c (val c) := (hex c).choose_spec
  obtain ⟨T,hT⟩ := actual_finite_member_set R empty hEmpty ins (val ∘ e.symm)
  refine ⟨T,?_ ,?_⟩
  · intro v hv
    obtain ⟨i,rfl⟩ := (hT _).mp hv
    exact ⟨e.symm i,spec _⟩
  · intro c
    refine ⟨val c,(hT _).mpr ⟨e c,?_⟩,spec c⟩
    change val c=val (e.symm (e c))
    rw [e.symm_apply_apply]

end RawSquareLinearRoster
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.RawSquareLinearRoster.equiv
#print axioms InvariantsUniversality.GregoryFragment.RawSquareLinearRoster.exists_physical
