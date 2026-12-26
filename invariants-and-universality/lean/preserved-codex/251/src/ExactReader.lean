import CellCode
import HomCopy

/-! Least-Supports 1202–1205. A Borel test transported to an exact image.
The inverse exists on the image even when the parameter space is empty. -/

open Set Function

namespace LS.IdealPrime

section Inverse

variable {Z W Y : Type*} [MeasurableSpace Z] [MeasurableSpace W] [MeasurableSpace Y]
  {g : Z → W}

/-- Read the first coordinate by the measurable inverse on range g.
Outside that Borel range the section is empty. -/
noncomputable def transportTest (hg : MeasurableEmbedding g) (A : Set (Z × Y)) :
    Set (W × Y) :=
  Prod.map (Subtype.val : range g → W) id ''
    (Prod.map hg.equivRange.symm id ⁻¹' A)

theorem measurable_transportTest (hg : MeasurableEmbedding g)
    {A : Set (Z × Y)} (hA : MeasurableSet A) : MeasurableSet (transportTest hg A) := by
  have hi := MeasurableEmbedding.subtype_coe hg.measurableSet_range
  apply (hi.prodMap (MeasurableEmbedding.id (α := Y))).measurableSet_image.mpr
  exact hA.preimage (hg.equivRange.symm.measurableEmbedding.prodMap
    (MeasurableEmbedding.id (α := Y))).measurable

omit [MeasurableSpace Y] in
theorem read_transportTest (hg : MeasurableEmbedding g)
    (A : Set (Z × Y)) (z : Z) (y : Y) :
    (g z, y) ∈ transportTest hg A ↔ (z,y) ∈ A := by
  constructor
  · rintro ⟨⟨w,b⟩,hw,he⟩
    have hw' : w = hg.equivRange z := by
      rw [hg.equivRange_apply]
      exact Subtype.ext (congrArg Prod.fst he)
    have hb : b = y := congrArg Prod.snd he
    change (hg.equivRange.symm w,b) ∈ A at hw
    rwa [hw',hb,hg.equivRange.symm_apply_apply] at hw
  · intro h
    refine ⟨(hg.equivRange z,y),?_,by rw [hg.equivRange_apply]; rfl⟩
    change (hg.equivRange.symm (hg.equivRange z),y) ∈ A
    rwa [hg.equivRange.symm_apply_apply]

omit [MeasurableSpace Y] in
theorem transportTest_off (hg : MeasurableEmbedding g)
    (A : Set (Z × Y)) {w : W} (hw : w ∉ range g) (y : Y) :
    (w,y) ∉ transportTest hg A := by
  rintro ⟨⟨a,b⟩,_,he⟩
  have ha : a.val = w := congrArg Prod.fst he
  exact hw (ha ▸ a.property)

end Inverse

variable {J : Type} [Countable J] {Y : Type*} [TopologicalSpace Y] [PolishSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {f : X J → Y}

theorem exact_inverse (hf : Continuous f) (hi : Injective f) :
    MeasurableSet (range f) ∧ ∃ r : range f → X J, Measurable r ∧
      (∀ x, r ⟨f x,mem_range_self x⟩ = x) ∧ ∀ y, f (r y) = y.val := by
  have e := hf.measurable.measurableEmbedding hi
  refine ⟨e.measurableSet_range, e.equivRange.symm, e.equivRange.symm.measurable, ?_, ?_⟩
  · intro x
    simpa only [e.equivRange_apply] using e.equivRange.symm_apply_apply x
  · intro y
    simpa only [e.equivRange_apply] using congrArg Subtype.val (e.equivRange.apply_symm_apply y)

/-- On the actual code image recover the pair by first applying the inverse
of f on its full range, then the inverse of the one-cell encoder. -/
theorem recover_pair {F : Setoid Y} (hf : Continuous f) (hi : Injective f)
    (hhom : Hom F f) (c : J × ℕ) (D : Type*) [MeasurableSpace D] [StandardBorelSpace D] :
    let code := f ∘ writeCell (D := D) c
    MeasurableEmbedding code ∧ (∀ z, F.r (code z) (f z.1)) ∧
      ∃ read : range code → X J × D, Measurable read ∧
        (∀ z, read ⟨code z,mem_range_self z⟩ = z) ∧ (∀ w, code (read w) = w.val) := by
  intro code
  obtain ⟨_,r,hr,hrx,_⟩ := exact_inverse hf hi
  have ec := writeCell_embedding c D
  have eb : MeasurableEmbedding code := (hf.measurable.measurableEmbedding hi).comp ec
  have sub (w : range code) : w.val ∈ range f := by
    obtain ⟨z,hz⟩ := w.property
    exact ⟨_,hz⟩
  let u (w : range code) := r ⟨w.val, sub w⟩
  have hu : Measurable u := hr.comp (measurable_subtype_coe.subtype_mk (h := sub))
  have eq (z : X J × D) : u ⟨code z, mem_range_self z⟩ = writeCell c z := hrx _
  have mem (w : range code) : u w ∈ range (writeCell (D := D) c) := by
    rcases w with ⟨_,⟨z,rfl⟩⟩
    exact ⟨z,(eq z).symm⟩
  let read (w : range code) := ec.equivRange.symm ⟨u w,mem w⟩
  have inv (z : X J × D) : read ⟨code z,mem_range_self z⟩ = z := by
    apply ec.equivRange.injective
    unfold read
    rw [ec.equivRange.apply_symm_apply, ec.equivRange_apply]
    exact Subtype.ext (eq z)
  refine ⟨eb,fun z => hhom _ _ (writeCell_related c z),read,
    ec.equivRange.symm.measurable.comp (hu.subtype_mk (h := mem)),inv,?_⟩
  rintro ⟨_,⟨z,rfl⟩⟩
  exact congrArg code (inv z)

/-- The Borel subset of Y² first inverts f, then reads the one-cell code.
Its section on the composite image agrees pointwise with the requested section. -/
theorem one_cell_reader (hf : Continuous f) (hi : Injective f)
    (c : J × ℕ) {D : Type*} [MeasurableSpace D] [StandardBorelSpace D]
    {A : Set (X J × D × Y)} (hA : MeasurableSet A) :
    ∃ B : Set (Y × Y), MeasurableSet B ∧
      (∀ z : X J × D, ∀ y, (f (writeCell c z), y) ∈ B ↔ (z.1,z.2,y) ∈ A) ∧
      (∀ w ∉ range f, ∀ y, (w,y) ∉ B) := by
  have ef := hf.measurable.measurableEmbedding hi
  have ec := writeCell_embedding c D
  let A' : Set ((X J × D) × Y) := MeasurableEquiv.prodAssoc ⁻¹' A
  have hA' : MeasurableSet A' := hA.preimage MeasurableEquiv.prodAssoc.measurable
  refine ⟨transportTest ef (transportTest ec A'),
    measurable_transportTest ef (measurable_transportTest ec hA'), ?_,
    fun _ hw => transportTest_off ef _ hw⟩
  intro z y
  exact (read_transportTest ef _ _ _).trans (read_transportTest ec _ _ _)

end LS.IdealPrime
