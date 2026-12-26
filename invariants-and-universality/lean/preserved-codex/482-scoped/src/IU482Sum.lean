import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
The measurable disjoint sum and a two-valued homomorphism.
The relation in the codomain need not have a measurable graph.
-/

namespace InvariantsUniversality.Chapter4.HighTargets

universe u v w

variable {X : Type u} {Y : Type v} {Z : Type w}

/-- Equivalence within a summand, with no cross-summand pairs. -/
def sumRel (E : X → X → Prop) (F : Y → Y → Prop) : X ⊕ Y → X ⊕ Y → Prop
  | .inl x, .inl y => E x y
  | .inr x, .inr y => F x y
  | _, _ => False

theorem sum_equivalence {E : X → X → Prop} {F : Y → Y → Prop}
    (hE : Equivalence E) (hF : Equivalence F) : Equivalence (sumRel E F) where
  refl := by
    rintro (x | y)
    · exact hE.refl x
    · exact hF.refl y
  symm := by
    rintro (x | x) (y | y) h
    · exact hE.symm h
    · exact h
    · exact h
    · exact hF.symm h
  trans := by
    rintro (x | x) (y | y) (z | z) h k
    · exact hE.trans h k
    · exact k
    · exact False.elim h
    · exact h
    · exact h
    · exact False.elim h
    · exact k
    · exact hF.trans h k

variable [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- A measurable reduction, with both implications required on all pairs. -/
def Reduces (E : X → X → Prop) (F : Y → Y → Prop) : Prop :=
  ∃ f : X → Y, Measurable f ∧ ∀ x y, E x y ↔ F (f x) (f y)

theorem Reduces.trans {E : X → X → Prop} {F : Y → Y → Prop} {G : Z → Z → Prop}
    (h : Reduces E F) (k : Reduces F G) : Reduces E G := by
  obtain ⟨f, hf, ef⟩ := h
  obtain ⟨g, hg, eg⟩ := k
  exact ⟨g ∘ f, hg.comp hf, fun x y => (ef x y).trans (eg _ _)⟩

theorem left_reduces (E : X → X → Prop) (F : Y → Y → Prop) :
    Reduces E (sumRel E F) :=
  ⟨Sum.inl, measurable_inl, fun _ _ => Iff.rfl⟩

theorem right_reduces (E : X → X → Prop) (F : Y → Y → Prop) :
    Reduces F (sumRel E F) :=
  ⟨Sum.inr, measurable_inr, fun _ _ => Iff.rfl⟩

/-- In the sum topology the measurable sets are exactly the sets measurable on each side. -/
theorem sum_standard (X : Type u) (Y : Type v) [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y] : StandardBorelSpace (X ⊕ Y) := by
  let := upgradeStandardBorel X
  let := upgradeStandardBorel Y
  have : BorelSpace (X ⊕ Y) := by
    refine ⟨le_antisymm ?_ ?_⟩
    · intro s hs
      obtain ⟨hl, hr⟩ := measurableSet_sum_iff.mp hs
      have hs' : s = Sum.inl '' (Sum.inl ⁻¹' s) ∪ Sum.inr '' (Sum.inr ⁻¹' s) := by
        ext z
        cases z <;> simp
      rw [hs']
      let : MeasurableSpace (X ⊕ Y) := borel (X ⊕ Y)
      have : BorelSpace (X ⊕ Y) := ⟨rfl⟩
      exact (Topology.IsOpenEmbedding.inl.measurableEmbedding.measurableSet_image' hl).union
        (Topology.IsOpenEmbedding.inr.measurableEmbedding.measurableSet_image' hr)
    · refine MeasurableSpace.generateFrom_le fun s hs => ?_
      obtain ⟨hl, hr⟩ := isOpen_sum_iff.mp hs
      exact measurableSet_sum_iff.mpr ⟨hl.measurableSet, hr.measurableSet⟩
  infer_instance

/-- Under product distribution, the two diagonal blocks have the original graphs
and both off-diagonal blocks are empty. -/
theorem sum_borel (E : X → X → Prop) (F : Y → Y → Prop)
    (hE : MeasurableSet {p : X × X | E p.1 p.2})
    (hF : MeasurableSet {p : Y × Y | F p.1 p.2}) :
    MeasurableSet {p : (X ⊕ Y) × (X ⊕ Y) | sumRel E F p.1 p.2} := by
  let e := MeasurableEquiv.sumProdSum X Y X Y
  let s := {p : (X ⊕ Y) × (X ⊕ Y) | sumRel E F p.1 p.2}
  have hm : MeasurableSet (e.symm ⁻¹' s) :=
    measurableSet_sum_iff.mpr
      ⟨measurableSet_sum_iff.mpr ⟨hE, MeasurableSet.empty⟩,
       measurableSet_sum_iff.mpr ⟨MeasurableSet.empty, hF⟩⟩
  change MeasurableSet s
  rw [show s = e ⁻¹' (e.symm ⁻¹' s) by ext z; simp]
  exact hm.preimage e.measurable

/-- The actual restriction to the subtype, using its induced measurable structure. -/
def restricted (E : X → X → Prop) (s : Set X) (x y : s) : Prop := E x.1 y.1

/-- A reduction to a fiber contained in the range of a measurable embedding
can be factored through the embedding's source. -/
theorem restricted_reduces {D : X → X → Prop} {E : Y → Y → Prop}
    {i : Y → X} (hi : MeasurableEmbedding i) (he : ∀ x y, E x y ↔ D (i x) (i y))
    {s : Set X} (hs : s ⊆ Set.range i) : Reduces (restricted D s) E := by
  choose f hf using fun x : s => hs x.property
  refine ⟨f, hi.measurable_comp_iff.mp ?_, fun x y => ?_⟩
  · rw [show i ∘ f = (Subtype.val : s → X) by exact funext hf]
    exact measurable_subtype_coe
  · rw [he, hf, hf]
    exact Iff.rfl

/-- Every target with two inequivalent points admits a measurable homomorphism
for which no class preimage carries the entire source. -/
def NoPrimeTarget (D : X → X → Prop) : Prop :=
  ∀ (T : Type w) [MeasurableSpace T] (G : T → T → Prop), Equivalence G →
    ∀ a b, ¬ G a b →
      ∃ f : X → T, Measurable f ∧ (∀ x y, D x y → G (f x) (f y)) ∧
        ∀ z, MeasurableSet {x | G (f x) z} ∧ ¬ Reduces D (restricted D {x | G (f x) z})

/-- The two-valued map assigning one target point to each summand. -/
def bySummand (X : Type u) (Y : Type v) (a b : Z) : X ⊕ Y → Z :=
  Sum.elim (fun _ => a) (fun _ => b)

omit [MeasurableSpace Z] in
theorem fiber_cases (X : Type u) (Y : Type v) {G : Z → Z → Prop}
    (hG : Equivalence G) {a b : Z} (hab : ¬ G a b) (z : Z) :
    {x | G (bySummand X Y a b x) z} = Set.range Sum.inl ∨
    {x | G (bySummand X Y a b x) z} = Set.range Sum.inr ∨
    {x | G (bySummand X Y a b x) z} = ∅ := by
  by_cases ha : G a z
  · have hb : ¬ G b z := fun h => hab (hG.trans ha (hG.symm h))
    left
    ext x
    cases x <;> simp [bySummand, ha, hb]
  right
  by_cases hb : G b z
  · left
    ext x
    cases x <;> simp [bySummand, ha, hb]
  · right
    ext x
    cases x <;> simp [bySummand, ha, hb]

theorem sum_noPrimeTarget {E : X → X → Prop} {F : Y → Y → Prop}
    (hEF : ¬ Reduces E F) (hFE : ¬ Reduces F E) :
    NoPrimeTarget.{max u v, w} (sumRel E F) := by
  intro T _ G hG a b hab
  refine ⟨bySummand X Y a b, measurable_const.sumElim measurable_const, ?_, ?_⟩
  · rintro (x | x) (y | y) h
    · exact hG.refl a
    · exact False.elim h
    · exact False.elim h
    · exact hG.refl b
  · intro z
    have left : ∀ s : Set (X ⊕ Y), s ⊆ Set.range Sum.inl →
        ¬ Reduces (sumRel E F) (restricted (sumRel E F) s) := by
      intro s hs h
      have hi : MeasurableEmbedding (Sum.inl : X → X ⊕ Y) :=
        ⟨Sum.inl_injective, measurable_inl, fun _ ht => ht.inl_image⟩
      exact hFE (((right_reduces E F).trans h).trans
        (restricted_reduces hi (fun _ _ => Iff.rfl) hs))
    rcases fiber_cases X Y hG hab z with h | h | h
    · rw [h]
      exact ⟨measurableSet_range_inl, left _ (Set.Subset.refl _)⟩
    · rw [h]
      refine ⟨measurableSet_range_inr, fun k => ?_⟩
      have hi : MeasurableEmbedding (Sum.inr : Y → X ⊕ Y) :=
        ⟨Sum.inr_injective, measurable_inr, fun _ ht => ht.inr_image⟩
      exact hEF (((left_reduces E F).trans k).trans
        (restricted_reduces hi (fun _ _ => Iff.rfl) (Set.Subset.refl _)))
    · rw [h]
      exact ⟨MeasurableSet.empty, left _ (Set.empty_subset _)⟩

end InvariantsUniversality.Chapter4.HighTargets
