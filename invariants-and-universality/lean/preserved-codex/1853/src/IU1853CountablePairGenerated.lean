import IU1853ColourStages
import IU1853DerivativeAssembly

open Set Function Order TopologicalSpace
open scoped Topology Cardinal

namespace InvariantsUniversality.Return.CountableSeparation

universe u

/-- The two-color derivatives commute with clopen restriction. The
starting set already restricts both colors at each subsequent step. -/
theorem colourStage_clopen (H P K : Set Cantor) {U : Set Cantor} (hu : IsClopen U)
    (α : Ordinal.{0}) : colourStage H P (U ∩ K) α = U ∩ colourStage H P K α := by
  have restrict (T : Set Cantor) : closure (U ∩ T) = U ∩ closure T :=
    Set.Subset.antisymm
      (subset_inter (closure_minimal inter_subset_left hu.isClosed)
        (closure_mono inter_subset_right)) hu.isOpen.inter_closure
  induction α using Ordinal.limitRecOn with
  | zero => rw [colourStage_zero,colourStage_zero]
  | add_one a ih =>
    rw [← succ_eq_add_one,colourStage_succ,colourStage_succ,ih,
      inter_assoc,inter_assoc U _ P,restrict,restrict]
    exact Set.ext fun _ => ⟨fun h => ⟨h.1.1,h.1.2,h.2.2⟩,
      fun h => ⟨⟨h.1,h.2.1⟩,h.1,h.2.2⟩⟩
  | limit a ha ih =>
    rw [colourStage_limit H P _ ha,colourStage_limit H P _ ha]
    ext p
    constructor
    · intro h
      have hp (b : Iio a) : p ∈ U ∩ colourStage H P K b.val := by
        rw [← ih b.val b.property]
        exact mem_iInter.1 h b
      exact ⟨(hp ⟨0,ha.pos⟩).1,mem_iInter.2 fun b => (hp b).2⟩
    · intro h
      apply mem_iInter.2
      intro b
      rw [ih b.val b.property]
      exact ⟨h.1,mem_iInter.1 h.2 b⟩

/-- Induct on an empty-stage bound of each piece. At a successor the
preceding stage is the last possible nonempty one. Compactness lowers
the bound at a limit. -/
theorem goodOn_of_stage_miss {N : Type u} [Countable N] {I : PrintedIdeal N}
    (hF : IsFrechet I) (R : CantorRepresentation I) (α : Ordinal.{0}) :
    ∀ U : Set Cantor, IsClopen U → Disjoint U (colourStage R.H R.P (accumulation R.e univ) α) →
      GoodOn I (R.e ⁻¹' U) := by
  have hK : IsClosed (accumulation R.e univ) := accumulationSet_isClosed _
  induction α using Ordinal.limitRecOn with
  | zero =>
    intro U hu hd
    rw [colourStage_zero] at hd
    exact fun h => (h (finite_of_clopen_miss R hu hd)).elim
  | add_one a ih =>
    intro U hu hd
    rw [← succ_eq_add_one, colourStage_succ] at hd
    exact goodOn_successor hF R hu (colourStage_closed R.H R.P hK a)
      (colourStage_subset R.H R.P hK a) hd ih
  | limit a ha ih =>
    intro U hu hd
    obtain ⟨b,hb,hmiss⟩ := earlier_of_limit_miss hK ha hu.isClosed.isCompact hd
    exact ih b hb U hu hmiss

theorem generated_of_two_Gdelta_colours {N : Type u} [Countable N] [Infinite N]
    {I : PrintedIdeal N} (hF : IsFrechet I) (R : CantorRepresentation I)
    (hh : IsGδ R.H) (hp : IsGδ R.P) : GeneratedClass I := by
  obtain ⟨a,_,he⟩ := exists_last_colourStage (accumulationSet_isClosed _)
    R.accumulation_nonempty R.full R.disjoint hh hp
  have h := goodOn_of_stage_miss hF R (succ a) univ isClopen_univ (by
    rw [he]
    exact disjoint_empty _)
  rw [preimage_univ] at h
  exact generated_of_univ h

/-- Classification of orthogonal pairs, (2) implies (3).
The given ideal and its polar share a single Cantor representation.
Neither the whole power set nor finite pieces are excluded. -/
theorem printed_1853_countable_pair_generated {N : Type u} [Countable N] [Infinite N]
    (I : PrintedIdeal N) (hF : IsFrechet I)
    (h : omegaWitnessNumber I ≤ ℵ₀ ∧ omegaWitnessNumber (polar I) ≤ ℵ₀) :
    GeneratedClass I := by
  have hsep := printed_1851_countableIntersection_implies_countablySeparated I
    ((printed_1851_m_le_aleph0_iff_countableIntersection I hF).1 h.1)
  obtain ⟨R⟩ := cantorRepresentation_of_countablySeparated I hF hsep
  obtain ⟨ha,hb⟩ := both_countable_implies_analytic I hF h
  obtain ⟨hh,hp,_⟩ := analytic_pair_same_partition hF R ha hb
  exact generated_of_two_Gdelta_colours hF R hh hp

#print axioms colourStage_clopen
#print axioms goodOn_of_stage_miss
#print axioms generated_of_two_Gdelta_colours
#print axioms printed_1853_countable_pair_generated

end InvariantsUniversality.Return.CountableSeparation
