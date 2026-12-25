import IU1853FanComb
import IU1853WFReader

open Set Function MeasureTheory

namespace InvariantsUniversality.Return.CountableSeparation

variable {N : Type*} {I : PrintedIdeal N}

theorem gapSide_polar (hF : IsFrechet I) (j : Bool) :
    (gapSide I j).carrier = (polar (gapSide I (!j))).carrier := by
  cases j
  · exact (polar_polar_carrier hF).symm
  · rfl

/-- A branch gives an infinite set on the opposite side via the actual
chain injection. Conversely a putative infinite intersection with that
side would contain a comb in the fixed color. -/
theorem trees_read_by_comb_side (hF : IsFrechet I) {u : BinNode → N}
    (hu : IsGapInjection I u) {φ : BinNode → BinNode} (hφ : Injective φ)
    (hp : PreservesDirections φ) {j : Bool}
    (hj : ∀ t, IsZeroOneComb t → range t ⊆ range φ →
      u '' range t ∈ (gapSide I j).carrier)
    {T : Set (List ℕ)} (ht : NatTree T) :
    WellFoundedTree T ↔ (u ∘ φ ∘ teethMap (!j)) '' T ∈ (gapSide I j).carrier := by
  let i := !j
  let v := u ∘ φ ∘ teethMap i
  have hv : Injective v := hu.1.comp (hφ.comp (teethMap_injective i))
  constructor
  · intro hw
    rw [gapSide_polar hF j]
    intro B hB
    change (B ∩ v '' T).Finite
    by_contra hinf
    let A := T ∩ v ⁻¹' B
    have ha : A.Infinite := by
      intro hf
      apply hinf
      apply (hf.image v).subset
      rintro _ ⟨hb,⟨s,hs,rfl⟩⟩
      exact ⟨s,⟨hs,hb⟩,rfl⟩
    obtain ⟨t,hcomb,hts⟩ := fan_comb_in_image ht hw inter_subset_left ha i hp
    have hsub : range t ⊆ range φ := by
      intro y hy
      obtain ⟨s,_,e⟩ := hts hy
      exact ⟨teethMap i s,e⟩
    have hmem := hj t hcomb hsub
    rw [gapSide_polar hF j] at hmem
    apply comb_image_infinite hu hcomb
    apply (hmem B hB).subset
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨s,hs,rfl⟩ := hts hy
    exact ⟨hs.2,mem_image_of_mem u hy⟩
  · rintro hmem ⟨x,hx⟩
    let a := φ ∘ teethMap i ∘ stem x
    have hc : IsBinaryChain i a := fun n => hp _ _ i (teethMap_branch i x n)
    have hB := hu.2 i a hc
    have hinj : Injective (stem x) := by
      intro m n he
      simpa only [stem,List.length_ofFn] using congrArg List.length he
    rw [gapSide_polar hF j] at hmem
    apply infinite_range_of_injective (hv.comp hinj)
    apply (hmem _ hB).subset
    rintro _ ⟨n,rfl⟩
    exact ⟨mem_image_of_mem u (mem_range_self (f := a) n),mem_image_of_mem v (hx n)⟩

/-- The map from all subsets of the natural tree is continuous in the
membership bits. The equivalence is needed just on trees. -/
theorem homogeneous_subtree_tree_reader (hF : IsFrechet I) {u : BinNode → N}
    (hu : IsGapInjection I u) {φ : BinNode → BinNode} (hh : HomogeneousSubtree I u φ) :
    ∃ j, ∃ f : (List ℕ → Bool) → (N → Bool), Continuous f ∧
      (∀ a, bitSubset (f a) = (u ∘ φ ∘ teethMap (!j)) '' bitSubset a) ∧
      ∀ a, NatTree (bitSubset a) →
        (WellFoundedTree (bitSubset a) ↔ f a ∈ analyticIdealCodes (gapSide I j)) := by
  obtain ⟨j,hj⟩ := homogeneous_comb_side hF hu hh
  obtain ⟨f,hc,hf⟩ := tree_image_continuous
    (hu.1.comp (hh.1.comp (teethMap_injective (!j))))
  refine ⟨j,f,hc,hf,?_⟩
  intro a ha
  change _ ↔ bitSubset (f a) ∈ (gapSide I j).carrier
  rw [hf]
  exact trees_read_by_comb_side hF hu hh.1 hh.2.1 hj ha

#print axioms gapSide_polar
#print axioms trees_read_by_comb_side
#print axioms homogeneous_subtree_tree_reader

end InvariantsUniversality.Return.CountableSeparation
