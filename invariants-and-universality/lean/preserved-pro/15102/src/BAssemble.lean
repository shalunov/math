import BSystem

namespace Blocks.System
universe u
open scoped Classical
variable {k D B L I : Type u} [Field k] [AddCommGroup D] [Module k D]
  {lie : Bool} {T : Set (Term k × Term k)} {n : ℕ}
  {P : I → Sheet k D B L} (A : System P lie T n)

/-- The table prescribes both coordinates on each represented set of labels.
Use one representative for each finite support, then extend linearly. -/
theorem assemble (he : Exact lie T n) (hc : Coherent P n) :
    ∃ Φ : A.E.V →ₗ[k] D × D, ∀ i x,
      Φ (retain A.gen A.del (P i).region x) = (P i).data (A.p i x) := by
  let F (s : Finset B) : A.E.V →ₗ[k] D × D :=
    if h : ∃ i, (s : Set B) ⊆ (P i).region then (P h.choose).data.comp (A.p h.choose)
    else 0
  have nil := he.1 _ _ A.model
  obtain ⟨Φ,hΦ⟩ := extend_by_support A.model.1 nil A.gen A.del F
  refine ⟨Φ,fun i x => ?_⟩
  have hx : x ∈ Submodule.span k (wordSet A.E.op A.g n) := by
    rw [wordSet_span A.model.1 nil A.gen]
    trivial
  refine Submodule.span_induction (p := fun z _ =>
    Φ (retain A.gen A.del (P i).region z) = (P i).data (A.p i z)) ?_ (by simp) ?_ ?_ hx
  · rintro _ ⟨r,hr,v,rfl⟩
    rw [retain_word,A.read_word]
    split
    · next hi =>
      let s := Finset.univ.image (Prod.fst ∘ v)
      have ex : ∃ j, (s : Set B) ⊆ (P j).region := ⟨i,hi⟩
      have hf : F s = (P ex.choose).data.comp (A.p ex.choose) := dite_eq_left ex
      rw [hΦ r hr v, hf, LinearMap.comp_apply, A.read_word]
      exact hc _ i r hr v (fun t => ex.choose_spec (Finset.mem_image_of_mem _ (Finset.mem_univ t)))
        (fun t => hi (Finset.mem_image_of_mem _ (Finset.mem_univ t)))
    · next hi =>
      obtain ⟨y,hy,hout⟩ := Set.not_subset.mp hi
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
      unfold Sheet.entry
      rw [word_zero _ _ _ j ((A.good i).2.2.1 (v j) hout),map_zero,map_zero]
  · intro x y _ _ hx hy
    simp only [map_add,hx,hy]
  · intro r x _ hx
    simp only [map_smul,hx]
end Blocks.System
