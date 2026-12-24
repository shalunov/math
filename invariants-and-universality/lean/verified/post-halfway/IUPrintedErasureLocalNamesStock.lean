import IUPrintedErasurePrefixMotionLawsStock
import IUPrintedErasureCategorySectionsStock
import IUPrintedErasureReaderStock

universe u
namespace InvariantsUniversality.Chapter4.Interval.ErasureNames
open Set Function Ordinal Topology TopologicalSpace MeasureTheory Filter
open scoped Classical Topology ErasureNames
noncomputable section
set_option maxHeartbeats 3500000
variable {b : Ordinal.{u}} {r : Rank b}
variable {H : Set (RawPlacementPresentation b)}

def namePrefix (r : Rank b) (x : RawPlacementPresentation b) : ShortRaw r :=
  cutRaw r (saturatedRaw x)

def nameEquality (D : ErasureReader H r) (x : RawPlacementPresentation b)
    (i n : ℕ) (g : PrefixMotion r) : Prop :=
  let p := pushPrefix g (namePrefix r x)
  D.enumerate n p=readLetterOn p x i

/-- A genuine nonempty finite cylinder on which the displayed enumerator
reads the actual letter outside a meagre set. -/
def nameWorks (D : ErasureReader H r) (x : RawPlacementPresentation b)
    (i n : ℕ) (C : SlotRequirements r) : Prop :=
  (slotCylinder C).Nonempty ∧ IsMeagre ({g | ¬nameEquality D x i n g}∩slotCylinder C)

theorem nameEquality_measurable [Countable (Rank b)] (D : ErasureReader H r) (i n : ℕ) :
    MeasurableSet {z : RawPlacementPresentation b×PrefixMotion r | nameEquality D z.1 i n z.2} := by
  let : BorelSpace (ShortRaw r) := inferInstance
  let : SecondCountableTopology (ShortRaw r) := inferInstance
  let : MeasurableEq (RawLetter r) := by
    let : BorelSpace (RawLetter r) := inferInstance
    let : SecondCountableTopology (RawLetter r) := inferInstance
    infer_instance
  let p (z : RawPlacementPresentation b×PrefixMotion r) := pushPrefix z.2 (namePrefix r z.1)
  have hP : Measurable p := (pushPrefix_continuous r).measurable.comp
    (measurable_snd.prodMk (((cutRaw_measurable r).comp saturatedRaw_measurable).comp measurable_fst))
  exact measurableSet_eq_fun ((D.measurable n).comp hP) (readLetterOn_measurable hP measurable_fst i)

theorem nameWorks_measurable [Countable (Rank b)] (D : ErasureReader H r)
    (i n : ℕ) (C : SlotRequirements r) : MeasurableSet {x | nameWorks D x i n C} := by
  by_cases hC : (slotCylinder C).Nonempty
  · let : PolishSpace (PrefixMotion r) := PolishSpace.mk
    let : SecondCountableTopology (RawPlacementPresentation b) := inferInstance
    let : BorelSpace (RawPlacementPresentation b) := inferInstance
    have h := nonmeagreSection_measurable (slotCylinder_basis r) (slotCylinder_countable r)
      (nameEquality_measurable D i n).compl (slotCylinder_open C)
    have eq : {x | nameWorks D x i n C} =
        (nonmeagreSection ({z : RawPlacementPresentation b×PrefixMotion r |
          nameEquality D z.1 i n z.2}ᶜ) (slotCylinder C))ᶜ := Set.ext fun x=>by
      simp [nameWorks,hC,nonmeagreSection]
      rfl
    exact eq ▸ h.compl
  · have eq : {x | nameWorks D x i n C}=∅ := by ext x; simp [nameWorks,hC]
    exact eq.symm ▸ MeasurableSet.empty

theorem nameExists_of_reads [Countable (Rank b)] (D : ErasureReader H r)
    (x : RawPlacementPresentation b) (i : ℕ)
    (h : ∀ g : PrefixMotion r,∃ n,nameEquality D x i n g) :
    ∃ n C,nameWorks D x i n C := by
  let : PolishSpace (PrefixMotion r) := PolishSpace.mk
  have hNm : ∃ n : ℕ,¬IsMeagre {g | nameEquality D x i n g} := by
    by_contra h'
    push Not at h'
    have hU : (⋃ n : ℕ,{g | nameEquality D x i n g})=univ := Set.eq_univ_of_forall fun g=>
      mem_iUnion.mpr (h g)
    have meagre := isMeagre_iUnion h'
    rw [hU] at meagre
    exact not_isMeagre_of_isOpen isOpen_univ (show (univ : Set (PrefixMotion r)).Nonempty from ⟨fun _=>Equiv.refl _,mem_univ _⟩)
      meagre
  obtain ⟨n,hn⟩ := hNm
  have hMeas : MeasurableSet {g | nameEquality D x i n g} :=
    (nameEquality_measurable D i n).preimage (measurable_const.prodMk measurable_id)
  obtain ⟨V,hV,⟨g,hg⟩,_,hsmall⟩ := localize_meagre_complement hMeas.baireMeasurableSet
    isOpen_univ (by simpa only [inter_univ] using hn)
  obtain ⟨_,⟨C,rfl⟩,hC,subsetC⟩ := (slotCylinder_basis r).exists_subset_of_mem_open hg hV
  exact ⟨n,C,⟨g,hC⟩,hsmall.mono (inter_subset_inter subset_rfl subsetC)⟩

theorem nameExists [Countable (Rank b)] (D : ErasureReader H r)
    {x y : RawPlacementPresentation b} (hy : y∈H) (i j : ℕ)
    (hPref : ∀ q : Before r,PlacementRosterLe x y q.1 ∧ PlacementRosterLe y x q.1)
    (hEq : placementLetterEq x y r i j) :
    ∃ n C,nameWorks D x i n C := by
  apply nameExists_of_reads
  intro g
  let p := pushPrefix g (namePrefix r x)
  have hP := pushPrefix_isPrefixRoster g (saturatedRaw_prefix x r)
  have hY : isPrefixRoster p y := fun q=>⟨rosterLe_trans (hP q).1 (hPref q).1,
    rosterLe_trans (hPref q).2 (hP q).2⟩
  have he := readLetterOn_eq_of_letterEq p x y i j hEq
  exact D.covers p (readLetterOn p x i) ⟨y,hy,hY,j,he⟩

end
end InvariantsUniversality.Chapter4.Interval.ErasureNames

#print axioms InvariantsUniversality.Chapter4.Interval.ErasureNames.nameExists
#print axioms InvariantsUniversality.Chapter4.Interval.ErasureNames.nameWorks_measurable
