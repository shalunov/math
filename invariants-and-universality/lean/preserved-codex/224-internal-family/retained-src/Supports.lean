import Base

namespace RMatching
variable {I J D : Type*} {R : D → D → Prop} {X : I → D} {y z : J → D} {F : J → Finset I}

def Realizes (R : D → D → Prop) (X : I → D) (y : J → D) (F : J → Finset I) :=
  ∀ i j, i ∈ F j ↔ R (X i) (y j)

def marked (F : J → Finset I) : Set J := {j | (F j).Nonempty}
def used (F : J → Finset I) : Set I := {i | ∃ j, i ∈ F j}
def Separated (F : J → Finset I) := Pairwise (fun j k => Disjoint (F j) (F k))

noncomputable def delta (F : J → Finset I) (i : used F) : marked F :=
  ⟨Classical.choose i.property, i.val, Classical.choose_spec i.property⟩

theorem delta_mem (F : J → Finset I) (i : used F) : i.val ∈ F (delta F i).val :=
  Classical.choose_spec i.property

theorem delta_eq (sep : Separated F) {i : used F} {j : J} (h : i.val ∈ F j) :
    (delta F i).val = j :=
  Classical.byContradiction fun ne => Finset.disjoint_left.mp (sep ne) (delta_mem F i) h

theorem delta_surj (sep : Separated F) : Function.Surjective (delta F) := by
  intro j
  obtain ⟨i, hi⟩ := j.property
  exact ⟨⟨i, j.val, hi⟩, Subtype.ext (delta_eq sep hi)⟩

theorem delta_finite (F : J → Finset I) (j : marked F) :
    {i : used F | delta F i = j}.Finite := by
  refine ((F j.val).finite_toSet.preimage (f := @Subtype.val I (used F))
    Subtype.val_injective.injOn).subset ?_
  intro i (h : delta F i = j)
  exact h ▸ delta_mem F i

theorem normalized_same {H : Subgroup (Equiv.Perm J)} (sep : Separated F)
    (ry : Realizes R X y F) (rz : Realizes R X z F) (e : Same H y z) :
    Same (fixAt H (marked F)) y z := by
  obtain ⟨h, he⟩ := e
  refine ⟨⟨h.val, mem_fixAt.mpr ⟨h.property, ?_⟩⟩, he⟩
  rintro j ⟨i, hi⟩
  by_contra ne
  apply Finset.disjoint_left.mp (sep ne) _ hi
  rw [rz, he]
  exact (ry i j).mp hi

end RMatching
