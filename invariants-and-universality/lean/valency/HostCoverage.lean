module

public import Mathlib.SetTheory.Cardinal.Cofinality.Basic
public import Mathlib.SetTheory.Cardinal.Basic

@[expose] public section

universe u
open scoped Cardinal

namespace IU.Root

/-- A cardinal-bounded cover for a relation; no assumption of endomorphism or preorder. -/
def CofinalAt {X Y : Type u} (R : X → Y → Prop) (c : Cardinal.{u}) : Prop :=
  ∃ S : Set Y, Cardinal.mk S ≤ c ∧ ∀ x, ∃ y ∈ S, R x y

/-- Decode an entire covering family, without increasing its cardinal. -/
theorem cofinalAt_of_coding {X Y A B : Type u} {R : X → Y → Prop} {S : A → B → Prop}
    (code : X → A) (read : B → Y)
    (h : ∀ x b, S (code x) b → R x (read b)) (c : Cardinal.{u})
    (hc : CofinalAt S c) : CofinalAt R c := by
  obtain ⟨T,hT, Tall⟩ := hc
  refine ⟨read '' T, ?_, ?_⟩
  · exact Cardinal.mk_image_le.trans hT
  · intro x
    obtain ⟨b, hb, hcb⟩ := Tall (code x)
    exact ⟨read b, ⟨b,hb,rfl⟩, h x b hcb⟩

/-- `Order.cof` is the book's product cardinal when the covering relation is a preorder. -/
theorem orderCof_le_iff_cofinalAt {X : Type u} [Preorder X] (c : Cardinal.{u}) :
    Order.cof X ≤ c ↔ CofinalAt (fun (a b : X) => a ≤ b) c := by
  constructor
  · intro h
    obtain ⟨T, hT, hcard⟩ := Order.exists_cof_eq X
    exact ⟨T, hcard.le.trans h, hT⟩
  · rintro ⟨T,hT,hCof⟩
    exact (Order.cof_le hCof).trans hT

#print axioms cofinalAt_of_coding
#print axioms orderCof_le_iff_cofinalAt

end IU.Root
