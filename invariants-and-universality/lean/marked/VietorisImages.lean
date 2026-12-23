module

public import CompactRectangles

@[expose] public section

open Set Function Filter Topology TopologicalSpace
open scoped Topology
namespace InvariantsUniversality.CompactRectangles

def imageCandidate {P X Y : Type*} [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [Nonempty X] (f : P × X → Y) (hf : Continuous f) (p : P) : Candidate Y :=
  ⟨range (fun x => f (p,x)),isCompact_range (hf.comp (continuous_const.prodMk continuous_id)),
    range_nonempty _⟩

theorem continuous_imageCandidate {P X Y : Type*}
    [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [Nonempty X] (f : P × X → Y) (hf : Continuous f) :
    Continuous (imageCandidate f hf) := by
  refine continuous_generateFrom_iff.mpr fun U hU => ?_
  rcases hU with ⟨V,hV,rfl⟩ | ⟨V,hV,rfl⟩
  · refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
    have hsub : ({p} : Set P) ×ˢ (univ : Set X) ⊆ f ⁻¹' V := by
      rintro ⟨p',x⟩ ⟨hp',_⟩
      obtain rfl := hp'
      exact hp (mem_range_self x)
    obtain ⟨A,B,ha,_,hpA,hXB,hs⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_univ (hV.preimage hf) hsub
    apply mem_of_superset (ha.mem_nhds (hpA (mem_singleton _)))
    intro q hq y hy
    change y ∈ range (fun x => f (q,x)) at hy
    obtain ⟨x,hx⟩ := hy
    rw [← hx]
    exact hs ⟨hq,hXB (mem_univ x)⟩
  · have he : (imageCandidate f hf) ⁻¹' {K | (K.val ∩ V).Nonempty} =
        Prod.fst '' (f ⁻¹' V) := by
      ext p
      constructor
      · rintro ⟨_,⟨x,rfl⟩,hx⟩
        exact ⟨(p,x),hx,rfl⟩
      · rintro ⟨⟨p',x⟩,hx,hp⟩
        subst p
        exact ⟨_,mem_range_self x,hx⟩
    rw [he]
    exact isOpenMap_fst _ (hV.preimage hf)

end InvariantsUniversality.CompactRectangles
