import IU1853BinaryComb
import IU1853TeethMap

open Set Function MeasureTheory

namespace InvariantsUniversality.Return.CountableSeparation

/-- For an injection each output bit is either the input bit at the
unique preimage node or the constant false bit off the image. The
reader works for arbitrary sets of nodes, in particular for trees. -/
theorem tree_image_continuous {N : Type*} {v : List ℕ → N} (hv : Injective v) :
    ∃ f : (List ℕ → Bool) → (N → Bool), Continuous f ∧
      ∀ a, bitSubset (f a) = v '' bitSubset a := by
  classical
  let f (a : List ℕ → Bool) (x : N) : Bool :=
    if h : x ∈ range v then a (Classical.choose h) else false
  refine ⟨f,?_,?_⟩
  · apply continuous_pi
    intro x
    by_cases h : x ∈ range v
    · simp only [f,dif_pos h]
      exact continuous_apply _
    · simp only [f,dif_neg h]
      exact continuous_const
  · intro a
    ext x
    change f a x = true ↔ x ∈ v '' bitSubset a
    constructor
    · intro h
      by_cases hx : x ∈ range v
      · rw [show f a x = a (Classical.choose hx) from dif_pos hx] at h
        exact ⟨Classical.choose hx,h,Classical.choose_spec hx⟩
      · simp only [f,dif_neg hx] at h
        contradiction
    · rintro ⟨s,hs,rfl⟩
      have h : v s ∈ range v := mem_range_self s
      have he : Classical.choose h = s := hv (Classical.choose_spec h)
      simp only [f,dif_pos h,he]
      exact hs

/-- A Borel ideal pulls back to a Borel set of node codes under the
same image map used in the well-founded-tree reduction. -/
theorem measurable_tree_reader {N : Type*} [Countable N] {J : PrintedIdeal N}
    (hJ : MeasurableSet (analyticIdealCodes J)) {v : List ℕ → N} (hv : Injective v) :
    MeasurableSet {a : List ℕ → Bool | v '' bitSubset a ∈ J.carrier} := by
  obtain ⟨f,hf,hread⟩ := tree_image_continuous hv
  have e : {a : List ℕ → Bool | v '' bitSubset a ∈ J.carrier} =
      f ⁻¹' analyticIdealCodes J := by
    ext a
    change v '' bitSubset a ∈ J.carrier ↔ bitSubset (f a) ∈ J.carrier
    rw [hread]
  rw [e]
  exact hJ.preimage hf.measurable

#print axioms tree_image_continuous
#print axioms measurable_tree_reader

end InvariantsUniversality.Return.CountableSeparation
