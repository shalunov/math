import IUGregoryDenseROCompletionComparison
import IUGregoryStrictActualROIndependentProduct

namespace InvariantsUniversality.GregoryCollapse
open Set Function EastonGround InvariantsUniversality.HomogeneousHost
open scoped Classical
universe u v w

variable {B : Type u} {C : Type v} {D : Type w}
  [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra C] [CompleteBooleanAlgebra D]

/-- Ordinary forcing conditions in a complete Boolean algebra. -/
abbrev PositiveBoolCondition (B : Type*) [CompleteBooleanAlgebra B] :=
  {b : B // b ≠ ⊥}

def literalPositiveCompletion (B : Type*) [CompleteBooleanAlgebra B] :
    DenseROImage (PositiveBoolCondition B) B where
  image := Subtype.val
  le_iff := Iff.rfl
  nonzero := Subtype.property
  dense h := ⟨⟨_,h⟩,le_rfl⟩

/-- The specified abstract independent product is a completion of
the ordinary product of the two original nonzero forcing posets.
There is no identification with a Cartesian Boolean algebra. -/
def literalRectangleCompletion (H : IndependentBooleanProduct B C D) :
    DenseROImage (PositiveBoolCondition B × PositiveBoolCondition C) D where
  image p := H.left p.1.val ⊓ H.right p.2.val
  le_iff := by
    intro p q
    constructor
    · intro h
      exact ⟨H.left_reflect_rectangle p.2.property (h.trans inf_le_left),
        H.right_reflect_rectangle p.1.property (h.trans inf_le_right)⟩
    · intro h
      exact inf_le_inf (OrderHomClass.monotone H.left h.1) (OrderHomClass.monotone H.right h.2)
  nonzero p := H.nonzero p.1.property p.2.property
  dense := by
    intro d hd
    obtain ⟨b,c,hb,hc,h⟩ := H.rectangle d hd
    exact ⟨(⟨b,hb⟩,⟨c,hc⟩),h⟩

theorem literalRectangleCompletion_left_fromValue (H : IndependentBooleanProduct B C D)
    (b : B) :
    (literalRectangleCompletion H).fromValue (H.left b) =
      roFst ((literalPositiveCompletion B).fromValue b) := by
  let K := literalRectangleCompletion H
  let L := literalPositiveCompletion B
  apply le_antisymm
  · intro p hp
    have e : H.left p.1.val ⊓ H.right p.2.val ≤ H.left b :=
      (K.mem_fromValue (H.left b) p).mp hp
    exact (roFst_read (L.fromValue b) p.1 p.2).mpr
      ((L.mem_fromValue b p.1).mpr (H.left_reflect_rectangle p.2.property e))
  · intro p hp
    have e : p.1.val ≤ b := (L.mem_fromValue b p.1).mp
      ((roFst_read (L.fromValue b) p.1 p.2).mp hp)
    exact (K.mem_fromValue (H.left b) p).mpr
      (inf_le_left.trans (OrderHomClass.monotone H.left e))

theorem literalRectangleCompletion_right_fromValue (H : IndependentBooleanProduct B C D)
    (c : C) :
    (literalRectangleCompletion H).fromValue (H.right c) =
      roSnd ((literalPositiveCompletion C).fromValue c) := by
  let K := literalRectangleCompletion H
  let R := literalPositiveCompletion C
  apply le_antisymm
  · intro p hp
    have e : H.left p.1.val ⊓ H.right p.2.val ≤ H.right c :=
      (K.mem_fromValue (H.right c) p).mp hp
    exact (roSnd_read (R.fromValue c) p.1 p.2).mpr
      ((R.mem_fromValue c p.2).mpr (H.right_reflect_rectangle p.1.property e))
  · intro p hp
    have e : p.2.val ≤ c := (R.mem_fromValue c p.2).mp
      ((roSnd_read (R.fromValue c) p.1 p.2).mp hp)
    exact (K.mem_fromValue (H.right c) p).mpr
      (inf_le_right.trans (OrderHomClass.monotone H.right e))

theorem literalRectangleCompletion_left (H : IndependentBooleanProduct B C D) (b : B) :
    (literalRectangleCompletion H).orderIso (roFst ((literalPositiveCompletion B).fromValue b)) =
      H.left b := by
  rw [← literalRectangleCompletion_left_fromValue H b]
  exact (literalRectangleCompletion H).toValue_fromValue (H.left b)

theorem literalRectangleCompletion_right (H : IndependentBooleanProduct B C D) (c : C) :
    (literalRectangleCompletion H).orderIso (roSnd ((literalPositiveCompletion C).fromValue c)) =
      H.right c := by
  rw [← literalRectangleCompletion_right_fromValue H c]
  exact (literalRectangleCompletion H).toValue_fromValue (H.right c)

/-- Both coordinate events are transported by the very same
product-completion isomorphism. In particular the lift of the two
images of one old name is not chosen separately on the two sides. -/
theorem literalRectangleCompletion_sameBit (H : IndependentBooleanProduct B C D) (b : B) (c : C) :
    (literalRectangleCompletion H).orderIso
      ((actualPosetROIndependentProduct (PositiveBoolCondition B) (PositiveBoolCondition C)).sameBit
        ((literalPositiveCompletion B).fromValue b) ((literalPositiveCompletion C).fromValue c)) =
      H.sameBit b c := by
  change (literalRectangleCompletion H).orderIso
    ((roFst ((literalPositiveCompletion B).fromValue b) ⊓ roSnd ((literalPositiveCompletion C).fromValue c)) ⊔
      ((roFst ((literalPositiveCompletion B).fromValue b))ᶜ ⊓ (roSnd ((literalPositiveCompletion C).fromValue c))ᶜ)) =
    (H.left b ⊓ H.right c) ⊔ ((H.left b)ᶜ ⊓ (H.right c)ᶜ)
  simp only [map_sup, map_inf, map_compl', literalRectangleCompletion_left, literalRectangleCompletion_right]

end InvariantsUniversality.GregoryCollapse

#print axioms InvariantsUniversality.GregoryCollapse.literalRectangleCompletion_sameBit
