import IU1853SumPartition
import IU1853ClopenPartition

open Set Function

namespace InvariantsUniversality.Return.CountableSeparation

universe u

variable {N : Type u} [Countable N] {I : PrintedIdeal N}

/-- A finite split is a direct sum, since the two constituent sets
can always be joined in the ideal. -/
theorem goodOn_binary {A B : Set N} (hd : Disjoint A B) (ha : GoodOn I A) (hb : GoodOn I B) :
    GoodOn I (A ∪ B) := by
  let S : Bool → Set N := fun b => if b then B else A
  have hu : (⋃ i,S i) = A ∪ B := by
    ext x
    simp [S]
  refine goodOn_partition S hu ?_ ?_ ?_
  · intro i j hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · exact hd
    · exact hd.symm
    · exact (hij rfl).elim
  · intro i
    cases i
    · exact ha
    · exact hb
  · intro C hC
    refine ⟨fun h _ => I.subset_mem inter_subset_left h,fun h => ?_⟩
    have e : C ∩ A ∪ C ∩ B = C := by
      rw [← inter_union_distrib_left,inter_eq_left.mpr hC]
    exact e ▸ (show C ∩ A ∪ C ∩ B ∈ I.carrier from I.union_mem (h false) (h true))

/-- All accumulation points on F are allowed. The countable partition
off F still exhausts the original indices because the code is discrete. -/
theorem goodOn_single_colour (R : CantorRepresentation I) {U F : Set Cantor}
    (hu : IsClopen U) (hf : IsClosed F) (hk : F ⊆ accumulation R.e univ)
    (hc : U ∩ F ⊆ R.H)
    (ih : ∀ V : Set Cantor, IsClopen V → Disjoint V F → GoodOn I (R.e ⁻¹' V)) :
    GoodOn I (R.e ⁻¹' U) := by
  obtain ⟨V,hv,hd,he⟩ := open_disjoint_clopen_sequence (O := U \ F) (hu.isOpen.inter hf.isOpen_compl)
  let S (i : ℕ) := R.e ⁻¹' V i
  have hmiss (i : ℕ) : Disjoint (V i) F := by
    apply Set.disjoint_left.2
    intro p hp
    have h : p ∈ U \ F := he ▸ (show p ∈ ⋃ j,V j from mem_iUnion.2 ⟨i,hp⟩)
    exact h.2
  have hcover : (⋃ i,S i) = R.e ⁻¹' U := by
    unfold S
    rw [← preimage_iUnion,he]
    apply Set.Subset.antisymm (preimage_mono sdiff_subset)
    intro i hi
    exact ⟨hi,fun h => accumulation_univ_avoids_discrete_range R.discrete (hk h)
      (mem_range_self i)⟩
  refine goodOn_partition S hcover ?_ (fun i => ih _ (hv i) (hmiss i))
    (clopen_sum_criterion R hu hc hv he)
  intro i j hij
  exact Set.disjoint_left.2 fun _ h₁ h₂ => Set.disjoint_left.1 (hd hij) h₁ h₂

/-- At a stage whose next derivative misses U, separate the two compact
colors there. On the P side use the direct sum of local orthogonals
and take its polar, keeping the original code and partition. -/
theorem goodOn_successor (hF : IsFrechet I) (R : CantorRepresentation I)
    {U F : Set Cantor} (hu : IsClopen U) (hf : IsClosed F)
    (hk : F ⊆ accumulation R.e univ)
    (hd : Disjoint U (closure (F ∩ R.H) ∩ closure (F ∩ R.P)))
    (ih : ∀ V : Set Cantor, IsClopen V → Disjoint V F → GoodOn I (R.e ⁻¹' V)) :
    GoodOn I (R.e ⁻¹' U) := by
  have hs : Disjoint (U ∩ closure (F ∩ R.H)) (U ∩ closure (F ∩ R.P)) :=
    Set.disjoint_left.2 fun _ a b => Set.disjoint_left.1 hd a.1 ⟨a.2,b.2⟩
  obtain ⟨V,hv,hH,hP⟩ := compact_colours_separate
    (hu.isClosed.inter isClosed_closure).isCompact (hu.isClosed.inter isClosed_closure) hs
  have hColour {p : Cantor} (hp : p ∈ F) : p ∈ R.H ∨ p ∈ R.P :=
    show p ∈ R.H ∪ R.P from R.full.symm ▸ hk hp
  have hleft : GoodOn I (R.e ⁻¹' (U ∩ V)) := by
    apply goodOn_single_colour R (hu.inter hv) hf hk _ ih
    intro p hp
    exact (hColour hp.2).resolve_right (fun h => Set.disjoint_left.1 hP hp.1.2
      ⟨hp.1.1,subset_closure ⟨hp.2,h⟩⟩)
  have hright : GoodOn I (R.e ⁻¹' (U ∩ Vᶜ)) := by
    apply GoodOn.of_polar hF
    refine goodOn_single_colour (polarRepresentation hF R) (hu.inter hv.compl) hf hk ?_
      (fun W hw hD => (ih W hw hD).polar)
    intro p hp
    exact (hColour hp.2).resolve_left (fun h => hp.1.2 (hH ⟨hp.1.1,subset_closure ⟨hp.2,h⟩⟩))
  have hj := goodOn_binary (Set.disjoint_left.2 (fun _ h₁ h₂ => h₂.2 h₁.2)) hleft hright
  rwa [← preimage_union,← inter_union_distrib_left,union_compl_self,inter_univ] at hj

#print axioms goodOn_binary
#print axioms goodOn_single_colour
#print axioms goodOn_successor

end InvariantsUniversality.Return.CountableSeparation
