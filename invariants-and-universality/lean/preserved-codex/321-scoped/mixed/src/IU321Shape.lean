import IU321Interface
import IU321First

/-! Recovering equality kernels from the actual shape, then compressing
the joint tuple by the common first appearances of the two sides. -/

open Set Function InvariantsUniversality.RowPermutation

namespace IU321

variable {α β : Type*}

theorem bottom_mem (s : α → Xh) : (∅ : Set α) ∈ shape s :=
  mem_insert _ _

theorem top_mem (s : α → Xh) : (univ : Set α) ∈ shape s := by
  refine Or.inr ⟨∅, ?_⟩
  ext
  simp [block]

theorem column_mem (s : α → Xh) (r : C) : column s r ∈ shape s := by
  classical
  refine Or.inr ⟨{r}, ?_⟩
  ext
  simp [block]

theorem inter_mem {s : α → Xh} {U V : Set α} (hu : U ∈ shape s) (hv : V ∈ shape s) :
    U ∩ V ∈ shape s := by
  classical
  rcases hu with rfl | ⟨D, rfl⟩
  · simpa only [empty_inter] using bottom_mem s
  rcases hv with rfl | ⟨E, rfl⟩
  · simpa only [inter_empty] using bottom_mem s
  refine Or.inr ⟨D ∪ E, ?_⟩
  ext
  simp [block, or_imp, forall_and]

theorem eq_iff_all_columns (s : α → Xh) (a b : α) :
    s a = s b ↔ ∀ U ∈ shape s, a ∈ U ↔ b ∈ U := by
  constructor
  · intro h U hU
    rcases hU with rfl | ⟨D, rfl⟩
    · exact iff_of_false (notMem_empty _) (notMem_empty _)
    simp only [block, column, mem_ofPred_eq, h]
  · intro h
    apply Subtype.ext
    exact Set.ext fun r => h (column s r) (column_mem s r)

theorem same_kernel {s t : α → Xh} (h : shape s = shape t) (a b : α) :
    s a = s b ↔ t a = t b := by
  rw [eq_iff_all_columns s, eq_iff_all_columns t, h]

/-- Repetition is preimage on each entry, including both extrema. -/
theorem shape_pullback (π : α → β) (x : β → Xh) :
    shape (x ∘ π) = (Set.preimage π) '' shape x := by
  ext U
  constructor
  · rintro (rfl | ⟨D, rfl⟩)
    · exact ⟨∅, bottom_mem x, rfl⟩
    · exact ⟨block x D, Or.inr ⟨D, rfl⟩, rfl⟩
  · rintro ⟨V, hv, rfl⟩
    rcases hv with rfl | ⟨D, rfl⟩
    · exact bottom_mem _
    · exact Or.inr ⟨D, rfl⟩

theorem shape_pullback_iff {π : α → β} (hπ : Surjective π) (x y : β → Xh) :
    shape (x ∘ π) = shape (y ∘ π) ↔ shape x = shape y := by
  rw [shape_pullback, shape_pullback]
  exact (Set.image_injective.mpr (Set.preimage_injective.mpr hπ)).eq_iff

theorem joint_compression {m l : ℕ} {s s' : Fin m ↪ Xh} {t t' : Fin l ↪ Xh}
    (h : shape (joint s t) = shape (joint s' t')) :
    ∃ (p : Pattern m l) (x y : Fin p.k ↪ Xh),
      joint s t = x ∘ p.π ∧ joint s' t' = y ∘ p.π ∧ shape x = shape y := by
  obtain ⟨p, x, y, hx, hy⟩ := compress (joint s t) (joint s' t') s.injective t.injective
    (same_kernel h)
  refine ⟨p, x, y, hx, hy, (shape_pullback_iff p.onto x y).mp ?_⟩
  rwa [← hx, ← hy]

end IU321
