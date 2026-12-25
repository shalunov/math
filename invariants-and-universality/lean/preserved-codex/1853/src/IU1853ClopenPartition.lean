import IU1853PairConsequences

open Set Function Filter TopologicalSpace
open scoped Topology Cardinal

namespace InvariantsUniversality.Return.CountableSeparation

/-- Separate two compact colors by a finite union of basic cylinders. -/
theorem compact_colours_separate {A B : Set Cantor} (ha : IsCompact A) (hb : IsClosed B)
    (hd : Disjoint A B) : ∃ V : Set Cantor, IsClopen V ∧ A ⊆ V ∧ Disjoint V B := by
  classical
  have one (x : A) : ∃ F : Finset (ℕ × Bool), x.val ∈ finiteCylinder F ∧
      finiteCylinder F ⊆ Bᶜ :=
    exists_finiteCylinder_subset_of_mem_nhds
      (hb.isOpen_compl.mem_nhds (Set.disjoint_left.1 hd x.property))
  choose F hx hsub using one
  obtain ⟨t,ht⟩ := ha.elim_finite_subcover (fun x => finiteCylinder (F x))
    (fun x => (isClopen_finiteCylinder _).isOpen)
    (fun x h => mem_iUnion.2 ⟨⟨x,h⟩,hx ⟨x,h⟩⟩)
  refine ⟨_,isClopen_biUnion_finset (fun x _ => isClopen_finiteCylinder (F x)),ht,?_⟩
  apply Set.disjoint_left.2
  intro p hp
  obtain ⟨x,hx'⟩ := mem_iUnion.1 hp
  obtain ⟨_,h⟩ := mem_iUnion.1 hx'
  exact hsub x h

/-- Enumerate the cylinders contained in the given open set. Subtract
the finite union of all earlier cylinders to assign each point once. -/
theorem open_disjoint_clopen_sequence {O : Set Cantor} (ho : IsOpen O) :
    ∃ V : ℕ → Set Cantor, (∀ n, IsClopen (V n)) ∧
      Pairwise (fun i j => Disjoint (V i) (V j)) ∧ (⋃ n,V n) = O := by
  classical
  let D (n : ℕ) := finiteCylinder ((Encodable.decode (α:=Finset (ℕ × Bool)) n).getD ∅)
  let U (n : ℕ) := if D n ⊆ O then D n else ∅
  have hc (n : ℕ) : IsClopen (U n) := by
    unfold U
    split
    · exact isClopen_finiteCylinder _
    · exact isClopen_empty
  have hs (n : ℕ) : U n ⊆ O := by
    unfold U
    split
    · assumption
    · exact empty_subset _
  let V (n : ℕ) := U n \ ⋃ i ∈ Finset.range n, U i
  have hdis {m n : ℕ} (h : m < n) : Disjoint (V m) (V n) := by
    apply Set.disjoint_left.2
    intro x hm hn
    exact hn.2 (mem_iUnion.2 ⟨m,mem_iUnion.2 ⟨Finset.mem_range.2 h,hm.1⟩⟩)
  refine ⟨V,fun n => ?_,?_,?_⟩
  · have he : IsClopen (⋃ i ∈ Finset.range n,U i) :=
      isClopen_biUnion_finset fun i _ => hc i
    exact (hc n).inter he.compl
  · intro i j hij
    rcases lt_or_gt_of_ne hij with h|h
    · exact hdis h
    · exact (hdis h).symm
  · apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨n,hn⟩ := mem_iUnion.1 hx
      exact hs n hn.1
    · intro x hx
      obtain ⟨F,hF,hFO⟩ := exists_finiteCylinder_subset_of_mem_nhds (ho.mem_nhds hx)
      have h : ∃ n,x ∈ U n := by
        refine ⟨Encodable.encode F,?_⟩
        have e : D (Encodable.encode F) = finiteCylinder F := by
          simp only [D,Encodable.encodek,Option.getD_some]
        unfold U
        rw [e,if_pos hFO]
        exact hF
      refine mem_iUnion.2 ⟨Nat.find h,Nat.find_spec h,?_⟩
      intro hh
      obtain ⟨i,hi⟩ := mem_iUnion.1 hh
      obtain ⟨hlt,hx'⟩ := mem_iUnion.1 hi
      exact (Nat.not_le_of_gt (Finset.mem_range.1 hlt)) (Nat.find_min' h hx')

/-- A clopen piece missing the initial derivative contains only finitely
many code points. -/
theorem finite_of_clopen_miss {N : Type*} {I : PrintedIdeal N} (R : CantorRepresentation I)
    {U : Set Cantor} (hu : IsClopen U) (hd : Disjoint U (accumulation R.e univ)) :
    (R.e ⁻¹' U).Finite := by
  by_contra h
  obtain ⟨p,hp⟩ := accumulation_nonempty_of_infinite R.injective
    (show (R.e ⁻¹' U).Infinite from h)
  have hpU : p ∈ U := closure_minimal (image_preimage_subset R.e U) hu.isClosed
    (accumulationSet_subset_closure _ hp)
  exact Set.disjoint_left.1 hd hpU (accumulation_mono (Set.subset_univ _) hp)

/-- If the last stage has the allowed color, there is no restriction on
the support of the sum. Membership is detected on every clopen piece
off that stage. -/
theorem clopen_sum_criterion {N : Type*} {I : PrintedIdeal N} (R : CantorRepresentation I)
    {U F : Set Cantor} (hu : IsClopen U) (hc : U ∩ F ⊆ R.H)
    {V : ℕ → Set Cantor} (hv : ∀ i, IsClopen (V i)) (he : (⋃ i,V i) = U \ F)
    (B : Set N) (hb : B ⊆ R.e ⁻¹' U) :
    B ∈ I.carrier ↔ ∀ i, B ∩ R.e ⁻¹' V i ∈ I.carrier := by
  constructor
  · exact fun h _ => I.subset_mem inter_subset_left h
  · intro h
    apply (R.ideal_iff B).2
    intro p hp
    have hsub : R.e '' B ⊆ U := image_subset_iff.2 hb
    have hpU : p ∈ U := closure_minimal hsub hu.isClosed (accumulationSet_subset_closure _ hp)
    by_cases hf : p ∈ F
    · exact hc ⟨hpU,hf⟩
    have hpV : p ∈ ⋃ i,V i := he.symm ▸ (show p ∈ U \ F from ⟨hpU,hf⟩)
    obtain ⟨i,hi⟩ := mem_iUnion.1 hpV
    exact ((R.ideal_iff _).1 (h i)) (accumulation_inter_preimage_of_isOpen (hv i).isOpen hi hp)

#print axioms compact_colours_separate
#print axioms open_disjoint_clopen_sequence
#print axioms finite_of_clopen_miss
#print axioms clopen_sum_criterion

end InvariantsUniversality.Return.CountableSeparation
