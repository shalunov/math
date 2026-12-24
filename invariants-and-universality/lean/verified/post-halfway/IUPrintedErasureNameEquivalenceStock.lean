import IUPrintedErasureLocalNamesStock
import IUPrintedErasurePrefixAlignmentStock

universe u
namespace InvariantsUniversality.Chapter4.Interval.ErasureNames
open Set Function Ordinal Topology TopologicalSpace MeasureTheory Filter
open scoped Classical Topology ErasureNames
noncomputable section
set_option maxHeartbeats 3500000
variable {b : Ordinal.{u}} {r : Rank b}
variable {H : Set (RawPlacementPresentation b)}

theorem namePrefix_motion {x y : RawPlacementPresentation b} (π : PrefixMotion r)
    (hπ : ∀ q : Before r,∀ i,placementLetterEq x y q.1 i (π q i))
    (g : PrefixMotion r) :
    pushPrefix g (namePrefix r y)=pushPrefix (rightSubst π g) (namePrefix r x) := by
  rw [← pushPrefix_after π g]
  exact congrArg (pushPrefix g) (push_saturatedPrefix_of_match π x y hπ).symm

theorem nameEquality_translate {x y : RawPlacementPresentation b} (π : PrefixMotion r)
    (hπ : ∀ q : Before r,∀ i,placementLetterEq x y q.1 i (π q i))
    (D : ErasureReader H r) (i j n : ℕ) (h : placementLetterEq x y r i j) (g : PrefixMotion r) :
    nameEquality D y j n g ↔ nameEquality D x i n (rightSubst π g) := by
  change D.enumerate n (pushPrefix g (namePrefix r y))=
      readLetterOn (pushPrefix g (namePrefix r y)) y j ↔
    D.enumerate n (pushPrefix (rightSubst π g) (namePrefix r x))=
      readLetterOn (pushPrefix (rightSubst π g) (namePrefix r x)) x i
  rw [namePrefix_motion π hπ g,readLetterOn_eq_of_letterEq _ x y i j h]

theorem nameWorks_translate {x y : RawPlacementPresentation b} (π : PrefixMotion r)
    (hπ : ∀ q : Before r,∀ i,placementLetterEq x y q.1 i (π q i))
    (D : ErasureReader H r) (i j n : ℕ) (h : placementLetterEq x y r i j)
    (C : SlotRequirements r) (hC : nameWorks D x i n C) :
    nameWorks D y j n (translateSlots π C) := by
  constructor
  · obtain ⟨g,hg⟩ := hC.1
    rw [slotCylinder_translate]
    exact ⟨(rightSubst π).symm g,by simpa only [mem_preimage,Homeomorph.apply_symm_apply] using hg⟩
  · have e : {g | ¬nameEquality D y j n g}∩slotCylinder (translateSlots π C)=
        rightSubst π ⁻¹' ({g | ¬nameEquality D x i n g}∩slotCylinder C) := by
      ext g
      rw [slotCylinder_translate]
      exact and_congr_left' (not_congr (nameEquality_translate π hπ D i j n h g))
    rw [e]
    exact hC.2.preimage_of_isOpenMap (rightSubst π).continuous (rightSubst π).isOpenMap

theorem nameWorks_forces_letterEq_of_motion [Countable (Rank b)]
    {x y : RawPlacementPresentation b} (π : PrefixMotion r)
    (hπ : ∀ q : Before r,∀ i,placementLetterEq x y q.1 i (π q i))
    (D : ErasureReader H r) (i j n : ℕ) (C : SlotRequirements r)
    (hC : nameWorks D x i n C) (hD : nameWorks D y j n (translateSlots π C)) :
    placementLetterEq x y r i j := by
  let : PolishSpace (PrefixMotion r) := PolishSpace.mk
  let T := slotCylinder (translateSlots π C)
  have hm := (hC.2.preimage_of_isOpenMap (rightSubst π).continuous (rightSubst π).isOpenMap).union hD.2
  have notAll : ¬T⊆_ := fun h=>not_isMeagre_of_isOpen (slotCylinder_open _) hD.1 (hm.mono h)
  obtain ⟨g,hg,good⟩ := not_subset.mp notAll
  have hx : nameEquality D x i n (rightSubst π g) := by
    by_contra bad
    change g∈slotCylinder (translateSlots π C) at hg
    rw [slotCylinder_translate] at hg
    exact good (Or.inl ⟨bad,hg⟩)
  have hy : nameEquality D y j n g := by
    by_contra bad
    exact good (Or.inr ⟨bad,hg⟩)
  let p := pushPrefix g (namePrefix r y)
  have hP : p=pushPrefix (rightSubst π g) (namePrefix r x) := namePrefix_motion π hπ g
  have hRead : readLetterOn p x i=readLetterOn p y j := by
    change D.enumerate n (pushPrefix (rightSubst π g) (namePrefix r x))=
      readLetterOn (pushPrefix (rightSubst π g) (namePrefix r x)) x i at hx
    rw [←hP] at hx
    exact hx.symm.trans hy
  have hpX : isPrefixRoster p x := by
    rw [hP]
    exact pushPrefix_isPrefixRoster _ (saturatedRaw_prefix x r)
  exact (readLetterOn_eq_iff_of_prefix hpX
    (pushPrefix_isPrefixRoster _ (saturatedRaw_prefix y r)) i j).mp hRead

theorem repeated_name_transport [Countable (Rank b)] {x y : RawPlacementPresentation b}
    (hPre : ∀ q : Before r,PlacementRosterLe (repeatedRaw x) (repeatedRaw y) q.1 ∧
        PlacementRosterLe (repeatedRaw y) (repeatedRaw x) q.1)
    (D : ErasureReader H r) (i j n : ℕ) (C : SlotRequirements r)
    (he : placementLetterEq (repeatedRaw x) (repeatedRaw y) r i j)
    (hC : nameWorks D (repeatedRaw x) i n C) :
    ∃ C',nameWorks D (repeatedRaw y) j n C' ∧
      List.Forall₂ (slotRequestMatch (repeatedRaw x) (repeatedRaw y)) C C' := by
  have empty : (slotCylinder ([] : SlotRequirements r)).Nonempty :=
    ⟨fun _=>Equiv.refl _,by simp [slotCylinder]⟩
  obtain ⟨π,hπ,_⟩ := repeated_alignPrefix hPre empty empty List.Forall₂.nil
  exact ⟨translateSlots π C,nameWorks_translate π hπ D i j n he C hC,translatedSlots_match π hπ C⟩

theorem repeated_names_separate [Countable (Rank b)] {x y : RawPlacementPresentation b}
    (hPre : ∀ q : Before r,PlacementRosterLe (repeatedRaw x) (repeatedRaw y) q.1 ∧
        PlacementRosterLe (repeatedRaw y) (repeatedRaw x) q.1)
    (D : ErasureReader H r) (i j n : ℕ) {C C' : SlotRequirements r}
    (hC : nameWorks D (repeatedRaw x) i n C) (hC' : nameWorks D (repeatedRaw y) j n C')
    (hM : List.Forall₂ (slotRequestMatch (repeatedRaw x) (repeatedRaw y)) C C') :
    placementLetterEq (repeatedRaw x) (repeatedRaw y) r i j := by
  obtain ⟨π,hπ,e⟩ := repeated_alignPrefix hPre hC.1 hC'.1 hM
  rw [e] at hC'
  exact nameWorks_forces_letterEq_of_motion π hπ D i j n C hC hC'

end
end InvariantsUniversality.Chapter4.Interval.ErasureNames

#print axioms InvariantsUniversality.Chapter4.Interval.ErasureNames.repeated_name_transport
#print axioms InvariantsUniversality.Chapter4.Interval.ErasureNames.repeated_names_separate
