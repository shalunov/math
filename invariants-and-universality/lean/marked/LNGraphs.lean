module

-- Prove2me | solution 1 for LusinNovikov.exists_disjoint_injOn_fst_iUnion_eq_of_countable_sections
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-10-03T10:45:06.032965+00:00
-- url     : https://prove2.me/submissions/9461388d-77c7-4ff1-a261-20dea22e332d

-- Source snapshot: prove2me/formalpedia@919d330fa98a790175cff0dde487f3b2602b875f
-- Source Git blob: 850454790fd89ee2190fb6fd4140e566f70efe09; Apache-2.0 (the accompanying LICENSE).
-- Port: only proved declarations retained, with explicit imports and Lean 4.35 API fixes marked.

public import LNInjectiveCover

@[expose] public section


open MeasureTheory Set Function

namespace LusinNovikov

variable {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y]

theorem exists_disjoint_injOn_fst_iUnion_eq_of_countable_sections
    {P : Set (X × Y)} (hP : MeasurableSet P) (hcount : ∀ x, {y | (x, y) ∈ P}.Countable) :
    ∃ G : ℕ → Set (X × Y), (∀ n, MeasurableSet (G n)) ∧ (∀ n, Set.InjOn Prod.fst (G n)) ∧
      Pairwise (Function.onFun Disjoint G) ∧ ⋃ n, G n = P := by
  have := hP.standardBorel
  set g : P → X := fun p => p.1.1 with hg_def
  have hg : Measurable g := measurable_fst.comp measurable_subtype_coe
  have hfib : ∀ x, (g ⁻¹' {x}).Countable := by
    intro x
    refine MapsTo.countable_of_injOn (f := fun p : P => p.1.2) (t := {y | (x, y) ∈ P}) ?_ ?_
      (hcount x)
    · intro p hp
      simp only [mem_preimage, mem_singleton_iff, hg_def] at hp
      show (x, p.1.2) ∈ P
      rw [← hp]
      exact p.2
    · intro p hp q hq hpq
      simp only [mem_preimage, mem_singleton_iff, hg_def] at hp hq
      exact Subtype.ext (Prod.ext (hp.trans hq.symm) hpq)
  obtain ⟨S, hSm, hSi, hSu⟩ := exists_injOn_cover_of_countable_fibers hg hfib
  set G' : ℕ → Set (X × Y) := fun n => Subtype.val '' S n with hG'_def
  have hG'm : ∀ n, MeasurableSet (G' n) := fun n =>
    (MeasurableEmbedding.subtype_coe hP).measurableSet_image.2 (hSm n)
  have hG'i : ∀ n, InjOn Prod.fst (G' n) := by
    rintro n _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpq
    exact congrArg Subtype.val (hSi n hp hq hpq)
  have hG'u : ⋃ n, G' n = P := by
    simp only [hG'_def, ← image_iUnion, hSu, image_univ, Subtype.range_coe]
  refine ⟨disjointed G', MeasurableSet.disjointed hG'm,
    fun n => (hG'i n).mono (disjointed_subset G' n), disjoint_disjointed G', ?_⟩
  rw [iUnion_disjointed, hG'u]

end LusinNovikov


end

