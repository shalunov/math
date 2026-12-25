import IUGregoryActualGroundSlotRead
import IUGregoryActualNamedClosedWitnessCore
import IUGregoryActualRawFirstJumpComparability

namespace InvariantsUniversality.GregoryCollapse.CollapseCondition
open Set Function MeasureTheory EastonGround
open InvariantsUniversality.GregoryFragment InvariantsUniversality.HomogeneousHost
open InvariantsUniversality.GregoryPairs
open scoped Classical
universe d q

variable {D : Type d} [Infinite D]
local notation "B" => PosetRO (CollapseCondition D)

private def slotMatchCover {Q : Type q} [CompleteBooleanAlgebra Q]
    (f g : CompleteLatticeHom B Q) (i : ℕ) : Set Q :=
  range fun t : D × ℕ => f (slotEvent i t.1) ⊓ g (slotEvent t.2 t.1)

private theorem slotMatchCover_top {Q : Type q} [CompleteBooleanAlgebra Q]
    (f g : CompleteLatticeHom B Q) (i : ℕ) : sSup (slotMatchCover f g i) = ⊤ := by
  rw [slotMatchCover,sSup_range,iSup_prod]
  have each (a : D) : (⨆ j : ℕ,f (slotEvent i a) ⊓ g (slotEvent j a)) =
      f (slotEvent i a) := by
    rw [← inf_iSup_eq,← map_iSup,(groundEvents_partition a).1,map_top,inf_top_eq]
  simp only [each,← map_iSup,(slotEvents_partition i).1,map_top]

/-- The two actual collapse copies have the same roster even for an
uncountable original carrier. At each selected row, meet a cover that
matches that one ground element on the other side; do not ask one
countable filter to hit every element of an uncountable carrier. -/
theorem actual_paired_collapse_ranges_with_witnesses {Q : Type q} [CompleteBooleanAlgebra Q]
    (P : IndependentBooleanProduct B B Q) (g : D → Cantor)
    (W Z : NamedClosedWitness.DigitPartition B) :
    ForcesBorel (pairedName P (NamedClosedWitness.joinedWitnessName (groundBitEvent g) W)
      (NamedClosedWitness.joinedWitnessName (groundBitEvent g) Z))
      {z | range (evenRead (evenRead z)) = range (evenRead (oddRead z))} := by
  let U := NamedClosedWitness.joinedWitnessName (groundBitEvent g) W
  let V := NamedClosedWitness.joinedWitnessName (groundBitEvent g) Z
  let L := slotMatchCover P.left P.right
  let R := slotMatchCover P.right P.left
  let C := range L ∪ range R
  have m : MeasurableSet {z : ValueList |
      range (evenRead (evenRead z)) = range (evenRead (oddRead z))} :=
    measurable_rawRangeSetoid.preimage
      ((measurable_evenRead.comp measurable_evenRead).prodMk
        (measurable_evenRead.comp measurable_oddRead))
  refine ForcesBorel.of_reads m C ((countable_range _).union (countable_range _)) ?_ ?_
  · rintro _ (⟨i,rfl⟩ | ⟨i,rfl⟩)
    · exact slotMatchCover_top P.left P.right i
    · exact slotMatchCover_top P.right P.left i
  · intro M meet
    let z := booleanReadEnumeration M (pairedName P U V)
    have readL (i : ℕ) (a : D) (h : P.left (slotEvent i a) ∈ M.yes) :
        evenRead (evenRead z) i = g a := by
      calc
        _ = booleanReadEnumeration (M.pull P.left) (groundBitEvent g) i := by
          funext k
          change decide (pairedName P U V (2*(2*i)) k∈M.yes) =
            decide (P.left (groundBitEvent g i k)∈M.yes)
          rw [pairedName_even]
          simp only [U,NamedClosedWitness.joinedWitnessName_even]
        _ = g a := groundRead_of_slot g (M.pull P.left) i a h
    have readR (i : ℕ) (a : D) (h : P.right (slotEvent i a) ∈ M.yes) :
        evenRead (oddRead z) i = g a := by
      calc
        _ = booleanReadEnumeration (M.pull P.right) (groundBitEvent g) i := by
          funext k
          change decide (pairedName P U V (2*(2*i)+1) k∈M.yes) =
            decide (P.right (groundBitEvent g i k)∈M.yes)
          rw [pairedName_odd]
          simp only [V,NamedClosedWitness.joinedWitnessName_even]
        _ = g a := groundRead_of_slot g (M.pull P.right) i a h
    change range (evenRead (evenRead z)) = range (evenRead (oddRead z))
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨i,rfl⟩
      obtain ⟨_,⟨⟨a,j⟩,rfl⟩,h⟩ := meet (L i) (Or.inl ⟨i,rfl⟩)
      exact ⟨j,(readR j a (M.up h inf_le_right)).trans
        (readL i a (M.up h inf_le_left)).symm⟩
    · rintro _ ⟨i,rfl⟩
      obtain ⟨_,⟨⟨a,j⟩,rfl⟩,h⟩ := meet (R i) (Or.inr ⟨i,rfl⟩)
      exact ⟨j,(readL j a (M.up h inf_le_right)).trans
        (readR i a (M.up h inf_le_left)).symm⟩

theorem actual_collapse_one_ground_value_with_witness (g : D → Cantor)
    (W : NamedClosedWitness.DigitPartition B) (a : D) :
    ForcesBorel (NamedClosedWitness.joinedWitnessName (groundBitEvent g) W)
      {z | g a ∈ range (evenRead z)} := by
  let U := NamedClosedWitness.joinedWitnessName (groundBitEvent g) W
  let A : Set B := range (fun i : ℕ => slotEvent i a)
  have m : MeasurableSet {z : ValueList | g a ∈ range (evenRead z)} := by
    have e : {z : ValueList | g a ∈ range (evenRead z)} =
        ⋃ i : ℕ, {z : ValueList | evenRead z i = g a} := by
      ext z
      simp only [mem_ofPred_eq, mem_range, mem_iUnion]
    rw [e]
    exact MeasurableSet.iUnion fun i =>
      ((measurable_pi_apply i).comp measurable_evenRead) (measurableSet_singleton (g a))
  refine ForcesBorel.of_reads m {A} (Set.countable_singleton A) ?_ ?_
  · intro C h
    rw [Set.mem_singleton_iff.mp h]
    exact (sSup_range.trans (groundEvents_partition a).1)
  · intro M hit
    obtain ⟨_,⟨i,rfl⟩,h⟩ := hit A (mem_singleton A)
    have eq : evenRead (booleanReadEnumeration M U) i =
        booleanReadEnumeration M (groundBitEvent g) i := by
      funext k
      change decide (U (2*i) k ∈ M.yes) = decide (groundBitEvent g i k ∈ M.yes)
      simp only [U,NamedClosedWitness.joinedWitnessName_even]
    exact ⟨i,eq.trans (groundRead_of_slot g M i a h)⟩

end InvariantsUniversality.GregoryCollapse.CollapseCondition

#print axioms InvariantsUniversality.GregoryCollapse.CollapseCondition.actual_paired_collapse_ranges_with_witnesses
#print axioms InvariantsUniversality.GregoryCollapse.CollapseCondition.actual_collapse_one_ground_value_with_witness
