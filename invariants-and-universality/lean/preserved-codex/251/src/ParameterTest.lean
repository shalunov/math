import ClassIdeal
import ExactReader

/-! The unparameterized class test and its use in Least-Supports 1194–1205. -/

open Set Function MeasureTheory

namespace LS.IdealPrime

variable {Y : Type*} {F : Setoid Y}

def cls (F : Setoid Y) (y : Y) : Set Y := {z | F.r y z}

/-- The ideals are indexed by actual equivalence classes. A class carries
the relative measurable structure, whether or not it is Borel in Y. -/
structure Assignment (F : Setoid Y) where
  ideal : ∀ C : Set Y, C ∈ range (cls F) → SmallIdeal C

def Assignment.relative (I : Assignment F) (y : Y) : SmallIdeal (cls F y) :=
  I.ideal (cls F y) (mem_range_self y)

def Assignment.ambient (I : Assignment F) (y : Y) : SmallIdeal Y :=
  liftIdeal (cls F y) (I.relative y)

theorem cls_eq {y z : Y} (h : F.r y z) : cls F y = cls F z := by
  ext w
  exact ⟨F.iseqv.trans (F.iseqv.symm h), F.iseqv.trans h⟩

theorem Assignment.congr (I : Assignment F) {y z : Y} (h : F.r y z) :
    I.ambient y = I.ambient z := by
  let L : range (cls F) → SmallIdeal Y := fun C => liftIdeal C.val (I.ideal _ C.property)
  exact congrArg L (show (⟨_,mem_range_self y⟩ : range (cls F)) =
    ⟨_,mem_range_self z⟩ from Subtype.ext (cls_eq h))

theorem Assignment.whole_positive (I : Assignment F) (y : Y) :
    ¬ (I.ambient y).small (cls F y) := by
  change ¬ (I.relative y).small ((Subtype.val : cls F y → Y) ⁻¹' cls F y)
  rw [show (Subtype.val : cls F y → Y) ⁻¹' cls F y = univ from
    eq_univ_of_forall fun z => z.property]
  exact (I.relative y).proper

variable [MeasurableSpace Y]

/-- The sole Borel test assumed in the printed definition. -/
def ClassTest (I : Assignment F) : Prop :=
  ∀ B : Set (Y × Y), MeasurableSet B →
    MeasurableSet {y | (I.relative y).small {z : cls F y | (y,z.val) ∈ B}}

/-- Least-Supports 1039–1051, using only the stated relative Borel CCC. -/
structure Idealistic [TopologicalSpace Y] (F : Setoid Y) extends Assignment F where
  analytic : AnalyticSet {p : Y × Y | F.r p.1 p.2}
  chain : ∀ y, DisjointCCC (toAssignment.relative y)
  test : ClassTest toAssignment

variable {J : Type} [Countable J] [TopologicalSpace Y] [PolishSpace Y] [BorelSpace Y]
  {f : X J → Y} {D : Type*} [MeasurableSpace D] [StandardBorelSpace D]

/-- The original Y² test reads the requested section on exactly the same class.
This is equality of tests, with no measurability hypothesis on F or its classes. -/
theorem read_class_test (I : Assignment F) (hf : Continuous f) (hi : Injective f)
    (hhom : Hom F f) (c : J × ℕ) {A : Set (X J × D × Y)} (hA : MeasurableSet A) :
    ∃ B : Set (Y × Y), MeasurableSet B ∧
      {z : X J × D | (I.relative (f z.1)).small
        {y : cls F (f z.1) | (z.1,z.2,y.val) ∈ A}} =
      (f ∘ writeCell c) ⁻¹' {w | (I.relative w).small {y : cls F w | (w,y.val) ∈ B}} := by
  obtain ⟨B,hB,hr,_⟩ := one_cell_reader hf hi c hA
  refine ⟨B,hB,?_⟩
  ext z
  change (I.ambient (f z.1)).small {y | (z.1,z.2,y) ∈ A} ↔
    (I.ambient (f (writeCell c z))).small {y | (f (writeCell c z),y) ∈ B}
  have he := I.congr (hhom _ _ (writeCell_related c z))
  rw [he, show {y | (f (writeCell c z),y) ∈ B} = {y | (z.1,z.2,y) ∈ A}
    from Set.ext (hr z)]

/-- Least-Supports 1194–1205. The displayed positive section set is Borel for
every standard Borel D. On the subtype, y.val ranges over the whole F-class. -/
theorem parameter_positive [Nonempty J] {I : Assignment F} (ht : ClassTest I)
    (hf : Continuous f) (hi : Injective f) (hhom : Hom F f)
    {A : Set (X J × D × Y)} (hA : MeasurableSet A) :
    MeasurableSet {z : X J × D | ¬ (I.relative (f z.1)).small
      {y : cls F (f z.1) | (z.1,z.2,y.val) ∈ A}} := by
  obtain ⟨j⟩ := ‹Nonempty J›
  obtain ⟨B,hB,hr⟩ := read_class_test I hf hi hhom (j,0) hA
  apply MeasurableSet.compl (s := {z : X J × D | (I.relative (f z.1)).small
    {y : cls F (f z.1) | (z.1,z.2,y.val) ∈ A}})
  rw [hr]
  exact (ht _ hB).preimage (hf.measurable.comp (writeCell_embedding _ D).measurable)

end LS.IdealPrime
