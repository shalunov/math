import PosCat
import PosMeasure
import Mathlib.MeasureTheory.Constructions.Polish.Basic

open Set MeasureTheory

namespace FD

/-- Restrict to a partition of the index set, keeping the original coordinate types. -/
noncomputable def cut {X : ℕ → Type} [∀ i, TopologicalSpace (X i)] {A B C : Set ℕ}
    (e : A = B ∪ C) (d : Disjoint B C) : Part X A ≃ₜ (Part X B × Part X C) := by
  classical
  have hb : B ⊆ A := by rw [e]; exact subset_union_left
  have hc : C ⊆ A := by rw [e]; exact subset_union_right
  have rem (i : A) (h : i.val ∉ B) : i.val ∈ C :=
    (show i.val ∈ B ∪ C by rw [← e]; exact i.property).resolve_left h
  refine {
    toFun := fun x => (rest hb x, rest hc x)
    invFun := fun p i => if h : i.val ∈ B then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val, rem i h⟩
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := by unfold rest; fun_prop
    continuous_invFun := ?_ }
  · intro x
    funext i
    dsimp only
    split <;> rfl
  · intro p
    apply Prod.ext
    · funext i
      simp only [rest, dite_eq_left i.property]
    · funext i
      simp only [rest, dite_eq_right (disjoint_right.mp d i.property)]
  · apply continuous_pi
    intro i
    by_cases h : i.val ∈ B
    · simp only [dite_eq_left h]
      exact (continuous_apply _).comp continuous_fst
    · simp only [dite_eq_right h]
      exact (continuous_apply _).comp continuous_snd

structure Small (X : ℕ → Type) [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)] where
  N : ∀ A, Set (Part X A) → Prop
  mono : ∀ {A} {S T : Set (Part X A)}, S ⊆ T → N A T → N A S
  empty : ∀ A, N A ∅
  proper : ∀ A, ¬ N A univ
  union : ∀ {A} {ι : Type} [Countable ι] {f : ι → Set (Part X A)},
    (∀ i, N A (f i)) → N A (⋃ i, f i)
  sec : ∀ {A B C : Set ℕ} (e : A = B ∪ C) (d : Disjoint B C) {S : Set (Part X B × Part X C)},
    MeasurableSet S → MeasurableSet {x | ¬ N C {y | (x,y) ∈ S}} ∧
      (N A (cut e d ⁻¹' S) ↔ N B {x | ¬ N C {y | (x,y) ∈ S}})

theorem meagre_homeo {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (f : Y ≃ₜ Z) (S : Set Z) : IsMeagre (f ⁻¹' S) ↔ IsMeagre S := by
  refine ⟨fun h => ?_, IsMeagre.preimage_of_isOpenMap f.continuous f.isOpenMap⟩
  simpa only [image_preimage_eq _ f.surjective] using f.isInducing.isMeagre_image h

variable (X : ℕ → Type) [∀ i, TopologicalSpace (X i)] [∀ i, PolishSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)] [∀ i, Nonempty (X i)]

def catSmall : Small X where
  N _ := IsMeagre
  mono h := IsMeagre.mono h
  empty _ := IsMeagre.empty
  proper _ := not_isMeagre_of_isOpen isOpen_univ univ_nonempty
  union h := isMeagre_iUnion h
  sec {A B C} e d {S} hs :=
    ⟨(cat_section hs).1, (meagre_homeo (cut e d) _).trans (cat_section hs).2⟩

variable {X}

theorem cat_single (i : ℕ) (S : Set (X i)) :
    (catSmall X).N {i} {x | x ⟨i, mem_singleton i⟩ ∈ S} ↔ IsMeagre S :=
  meagre_homeo (Homeomorph.piUnique (fun j : ({i} : Set ℕ) => X j.val)) S

noncomputable def msSmall (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] :
    Small X where
  N A S := law μ A S = 0
  mono h := measure_mono_null h
  empty _ := measure_empty
  proper _ := by simp
  union h := measure_iUnion_null h
  sec {A B C} e d {S} hs := by
    obtain ⟨hm,he⟩ := measure_section (law μ B) (law μ C) hs
    have h : (law μ A).map (cut (X := X) e d) = (law μ B).prod (law μ C) := law_split μ e d
    rw [← h, Measure.map_apply (cut e d).measurable hs] at he
    exact ⟨hm, he⟩

#print axioms cut
#print axioms meagre_homeo
#print axioms catSmall
#print axioms cat_single
#print axioms msSmall

end FD
