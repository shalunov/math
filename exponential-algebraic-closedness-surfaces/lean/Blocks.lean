module
public import Grouping
@[expose] public section
noncomputable section
open Set Metric Filter Topology
namespace EAC.ResultI

variable {ι : Type}

theorem group_blocks (s : Finset ι) (b p : ι → ℂ → ℂ)
    (hb : ∀ i ∈ s, MeromorphicAt (b i) 0) (hp : ∀ i ∈ s, MeromorphicAt (p i) 0)
    (hs : ∃ i ∈ s, ∃ j ∈ s, ¬ SamePart (p i) (p j))
    (hn : ∀ t : Finset ι, t ⊂ s → t.Nonempty → ¬ ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      exponentialSum t b p z = 0) :
    ∃ (t : Finset ι) (B : ι → ℂ → ℂ), t ⊆ s ∧
      (∀ i ∈ s, ∃ j ∈ t, SamePart (p i) (p j)) ∧
      (∀ i ∈ t, UnitGerm (B i)) ∧
      (∀ i ∈ t, ∀ j ∈ t, i ≠ j → polar (p i - p j)) ∧
      exponentialSum t B p = exponentialSum s b p := by
  classical
  obtain ⟨π,hπ,hrel⟩ := representatives s p
  let t := s.image π
  let fiber (j : ι) := s.filter fun i => π i = j
  let B := fun j => blockCoeff (fiber j) b p (p j)
  have ht (j) (hj : j ∈ t) : j ∈ s ∧ π j = j := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    exact ⟨(hπ i hi).1,(hrel i hi _ (hπ i hi).1 (hπ i hi).2).symm⟩
  have sub : t ⊆ s := fun j hj => (ht j hj).1
  have he (j) (i) (hi : i ∈ fiber j) : SamePart (p i) (p j) := by
    obtain ⟨ha,rfl⟩ := Finset.mem_filter.mp hi
    exact (hπ i ha).2
  refine ⟨t,B,sub,fun i hi => ⟨π i,Finset.mem_image_of_mem _ hi,(hπ i hi).2⟩,?_,?_,?_⟩
  · intro j hj
    have hsub : fiber j ⊆ s := Finset.filter_subset _ _
    have hlt : fiber j ⊂ s := by
      refine ⟨hsub,fun hh => ?_⟩
      obtain ⟨i,hi,k,hk,hd⟩ := hs
      exact hd ((he j i (hh hi)).chain (he j k (hh hk)).swap)
    exact block_unit _ _ _ _ (fun i hi => hb i (hsub hi)) (he j)
      (hn _ hlt ⟨j,Finset.mem_filter.mpr (ht j hj)⟩)
  · intro i hi j hj hij
    by_contra! h
    have hle : 0 ≤ meromorphicOrderAt (p i - p j) 0 := not_lt.mp h
    have hsame := ((hp i (sub hi)).sub (hp j (sub hj))).meromorphicOrderAt_nonneg_iff.mp hle
    exact hij (((ht i hi).2.symm.trans (hrel i (sub hi) j (sub hj) hsame)).trans (ht j hj).2)
  · unfold exponentialSum
    rw [← Finset.sum_fiberwise_of_maps_to
      (show ∀ i ∈ s, π i ∈ t from fun i hi => Finset.mem_image_of_mem _ hi)
      (fun i => term (b i) (p i))]
    exact Finset.sum_congr rfl fun j _ => block_eq (fiber j) b p (p j)

theorem separate_nonzero (s : Finset ι) (b p : ι → ℂ → ℂ)
    (hb : ∀ i ∈ s, MeromorphicAt (b i) 0) (hp : ∀ i ∈ s, MeromorphicAt (p i) 0)
    (hs : ∃ i ∈ s, ∃ j ∈ s, ¬ SamePart (p i) (p j))
    (hn : ∀ t : Finset ι, t ⊂ s → t.Nonempty → ¬ ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      exponentialSum t b p z = 0) :
    ¬ ∀ᶠ z in 𝓝[≠] (0 : ℂ), exponentialSum s b p z = 0 := by
  obtain ⟨t,B,hsub,hrep,hB,hp',he⟩ := group_blocks s b p hb hp hs hn
  obtain ⟨i,hi,_⟩ := hs
  obtain ⟨j,hj,_⟩ := hrep i hi
  rw [← he]
  intro hz
  obtain ⟨z,hord,hz',hne⟩ := ((multiplicity t B p ⟨j,hj⟩ hB
    (fun k hk => hp k (hsub hk)) hp').and
    ((eventually_eventually_nhdsWithin.mpr hz).and self_mem_nhdsWithin)).exists
  rw [nhdsWithin_eq_nhds.mpr (isOpen_compl_singleton.mem_nhds hne)] at hz'
  exact (ne_top_of_lt hord) (analyticOrderAt_eq_top.mpr hz')
end EAC.ResultI
end
