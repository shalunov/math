import IUHyperfiniteFlipsExact951Stock
import PrintedLocalSelectionCategoryGeometry821
import DJKEmbedding
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Data.Nat.PSub
import Mathlib.Data.Set.Finite.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Order.Setoid.Basic
import Mathlib.Topology.Clopen
import Mathlib.Topology.InductiveDimension.Classes
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import LNEnumerate
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import PrintedClassHitTestIncidence843
import PrintedLocalSelectionMeasureBans821
import Mathlib.Data.Part
import Mathlib.Analysis.SpecificLimits.Basic
import PrintedRawMissingFairSplit841



namespace InvariantsUniversality.InvariantChoice.GenericHyperfinite

open Set Function MeasureTheory
open scoped Classical

variable {X : Type*}

/-- Membership in a true union of whole equivalence classes. -/
def ClassSaturated (E : Setoid X) (T : Set X) : Prop :=
  ∀ ⦃x y : X⦄, E x y → (x ∈ T ↔ y ∈ T)

/-- Move target-sheet points to an actual anchor outside the target, and
keep all other points at their original names. -/
noncomputable def patchRetract (T : Set X) (anchor : X → X) (x : X) : X :=
  if x ∈ T then anchor x else x

/-- The patched finite relation is a pullback, so its equivalence laws
are inherited exactly, not reproved by a transitive hull. -/
noncomputable def patchEquiv (E : Setoid X) (T : Set X) (anchor : X → X) : Setoid X :=
  Setoid.comap (patchRetract T anchor) E

theorem patchEquiv_old_le (E : Setoid X) (T : Set X) (anchor : X → X)
    (sat : ClassSaturated E T)
    (preserve : ∀ x ∈ T, ∀ y ∈ T, E x y → E (anchor x) (anchor y)) :
    E ≤ patchEquiv E T anchor := by
  refine Setoid.le_def.mpr fun {x y} h => ?_
  have he := sat h
  change E (patchRetract T anchor x) (patchRetract T anchor y)
  by_cases hx : x ∈ T
  · have hy := he.mp hx
    simpa only [patchRetract,ite_eq_left hx,ite_eq_left hy] using preserve x hx y hy h
  · have hy : y ∉ T := fun hy => hx (he.mpr hy)
    simpa only [patchRetract,ite_eq_right hx,ite_eq_right hy] using h

/-- Every new class consists of the original source class and at most one
original target class. This is an exact carrier statement, not just a
cardinality estimate for the patch. -/
theorem patchEquiv_class_exact (E : Setoid X) (T : Set X) (anchor : X → X)
    (sat : ClassSaturated E T)
    (out : ∀ x ∈ T, anchor x ∉ T)
    (matchClasses : ∀ x ∈ T, ∀ y ∈ T, E (anchor x) (anchor y) ↔ E x y)
    (x : X) :
    let b := patchRetract T anchor x
    {y | (patchEquiv E T anchor) x y} = {y | E b y} ∨
    ∃ a ∈ T, {y | (patchEquiv E T anchor) x y} = {y | E b y} ∪ {y | E a y} := by
  let b := patchRetract T anchor x
  have bout : b ∉ T := by
    by_cases hx : x ∈ T
    · simpa only [b,patchRetract,ite_eq_left hx] using out x hx
    · simpa only [b,patchRetract,ite_eq_right hx] using hx
  let V : Set X := {y | y ∈ T ∧ E b (anchor y)}
  by_cases hv : V.Nonempty
  · obtain ⟨a,ha,hab⟩ := hv
    refine Or.inr ⟨a,ha,?_⟩
    ext y
    change E b (patchRetract T anchor y) ↔ E b y ∨ E a y
    by_cases hy : y ∈ T
    · have hn : ¬ E b y := fun h => bout ((sat h).mpr hy)
      rw [patchRetract,ite_eq_left hy,or_iff_right hn,← matchClasses a ha y hy]
      exact ⟨fun h => E.trans (E.symm hab) h,fun h => E.trans hab h⟩
    · have hn : ¬ E a y := fun h => hy ((sat h).mp ha)
      rw [patchRetract,ite_eq_right hy,or_iff_left hn]
  · refine Or.inl ?_
    ext y
    change E b (patchRetract T anchor y) ↔ E b y
    by_cases hy : y ∈ T
    · have hnew : ¬ E b (anchor y) := fun h => hv ⟨y,hy,h⟩
      have hold : ¬ E b y := fun h => bout ((sat h).mpr hy)
      rw [patchRetract,ite_eq_left hy]
      exact ⟨fun h => (hnew h).elim, fun h => (hold h).elim⟩
    · rw [patchRetract,ite_eq_right hy]

theorem patchEquiv_finite (E : Setoid X) (T : Set X) (anchor : X → X)
    (sat : ClassSaturated E T) (out : ∀ x ∈ T, anchor x ∉ T)
    (matchClasses : ∀ x ∈ T, ∀ y ∈ T, E (anchor x) (anchor y) ↔ E x y)
    (hf : ∀ x, {y | E x y}.Finite) (x : X) :
    {y | (patchEquiv E T anchor) x y}.Finite := by
  rcases patchEquiv_class_exact E T anchor sat out matchClasses x with h | ⟨a,_,h⟩
  · rw [h]
    exact hf _
  · rw [h]
    exact (hf _).union (hf _)

theorem patchEquiv_stays_in_orbit (E R : Setoid X) (T : Set X) (anchor : X → X)
    (within : E ≤ R) (stay : ∀ x ∈ T, R x (anchor x)) :
    patchEquiv E T anchor ≤ R := by
  have every (x : X) : R x (patchRetract T anchor x) := by
    by_cases hx : x ∈ T
    · simpa only [patchRetract,ite_eq_left hx] using stay x hx
    · simpa only [patchRetract,ite_eq_right hx] using R.refl x
  refine Setoid.le_def.mpr fun {x y} h => ?_
  exact R.trans (every x) (R.trans ((Setoid.le_def.mp within) h) (R.symm (every y)))

theorem patchEquiv_borel [MeasurableSpace X] (E : Setoid X) (T : Set X) (anchor : X → X)
    (bE : MeasurableSet {p : X × X | E p.1 p.2})
    (bT : MeasurableSet T) (mA : Measurable anchor) :
    MeasurableSet {p : X × X | (patchEquiv E T anchor) p.1 p.2} := by
  have mR : Measurable (patchRetract T anchor) :=
    Measurable.ite bT mA measurable_id
  exact bE.preimage ((mR.comp measurable_fst).prodMk (mR.comp measurable_snd))

#print axioms patchEquiv_class_exact
#print axioms patchEquiv_finite
#print axioms patchEquiv_stays_in_orbit
#print axioms patchEquiv_borel
end InvariantsUniversality.InvariantChoice.GenericHyperfinite

namespace InvariantsUniversality.InvariantChoice.GenericHyperfinite

open Set Function Topology
open scoped Classical

variable {X : Type*} [TopologicalSpace X]

/-- A genuinely finite trivialization of whole classes by clopen
homeomorphic sheets. Each deck map lies in the ambient orbit relation. -/
structure ClopenClassChart (E R : Setoid X) where
  base : Set X
  base_clopen : IsClopen base
  deck : Finset (X ≃ₜ X)
  id_mem : Homeomorph.refl X ∈ deck
  orbit : ∀ h ∈ deck, ∀ x, R x (h x)
  separated : ∀ h ∈ deck, ∀ k ∈ deck, h ≠ k → Disjoint (h '' base) (k '' base)
  exactClass : ∀ x ∈ base, ∀ y, E x y ↔ ∃ h ∈ deck, h x = y

private theorem homeomorph_image_clopen (h : X ≃ₜ X) {A : Set X} (hA : IsClopen A) :
    IsClopen (h '' A) := by
  rw [show h '' A = h.symm ⁻¹' A by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa only [mem_preimage,h.symm_apply_apply] using hy
    · intro hx
      exact ⟨h.symm x,hx,h.apply_symm_apply x⟩]
  exact hA.preimage h.symm.continuous

def ClopenClassChart.support {E R : Setoid X} (C : ClopenClassChart E R) : Set X :=
  ⋃ h ∈ C.deck, h '' C.base

theorem ClopenClassChart.mem_support {E R : Setoid X} (C : ClopenClassChart E R) (x : X) :
    x ∈ C.support ↔ ∃ h ∈ C.deck, ∃ u ∈ C.base, h u = x := by
  simp only [support,mem_iUnion,exists_prop,mem_image]

theorem ClopenClassChart.support_clopen {E R : Setoid X} (C : ClopenClassChart E R) :
    IsClopen C.support :=
  isClopen_biUnion_finset (fun h _ => homeomorph_image_clopen h C.base_clopen)

theorem ClopenClassChart.base_subset_support {E R : Setoid X} (C : ClopenClassChart E R) :
    C.base ⊆ C.support :=
  fun x hx => (C.mem_support x).mpr ⟨Homeomorph.refl X,C.id_mem,x,hx,rfl⟩

theorem ClopenClassChart.support_saturated {E R : Setoid X} (C : ClopenClassChart E R) :
    ClassSaturated E C.support := by
  have forward (x y : X) (h : E x y) (hx : x ∈ C.support) : y ∈ C.support := by
    obtain ⟨g,hg,u,hu,e⟩ := (C.mem_support x).mp hx
    have rel : E u x := (C.exactClass u hu x).mpr ⟨g,hg,e⟩
    obtain ⟨k,hk,eq⟩ := (C.exactClass u hu y).mp (E.trans rel h)
    exact (C.mem_support y).mpr ⟨k,hk,u,hu,eq⟩
  exact fun {x y} h => ⟨forward x y h,forward y x (E.symm h)⟩

/-- Any class has at most one base name in its own local chart. -/
theorem ClopenClassChart.base_exact {E R : Setoid X} (C : ClopenClassChart E R)
    {x y : X} (hx : x ∈ C.base) (hy : y ∈ C.base) (h : E x y) : x = y := by
  obtain ⟨f,hf,ef⟩ := (C.exactClass x hx y).mp h
  have hId : f = Homeomorph.refl X := by
    by_contra hn
    exact Set.disjoint_left.mp (C.separated f hf (Homeomorph.refl X) C.id_mem hn)
      (show y ∈ f '' C.base from ⟨x,hx,ef⟩)
      (show y ∈ (Homeomorph.refl X) '' C.base from ⟨y,hy,rfl⟩)
  rwa [hId] at ef

/-- Trim the actual base but keep all its original finite sheets. -/
def ClopenClassChart.trim {E R : Setoid X} (C : ClopenClassChart E R) (U : Set X)
    (hU : IsClopen U) (le : U ⊆ C.base) : ClopenClassChart E R where
  base := U
  base_clopen := hU
  deck := C.deck
  id_mem := C.id_mem
  orbit := C.orbit
  separated := fun h hh k hk ne => (C.separated h hh k hk ne).mono (image_mono le) (image_mono le)
  exactClass := fun x hx => C.exactClass x (le hx)

theorem ClopenClassChart.trim_support_subset {E R : Setoid X} (C : ClopenClassChart E R)
    {U : Set X} (hU : IsClopen U) (le : U ⊆ C.base) :
    (C.trim U hU le).support ⊆ C.support := by
  intro x hx
  obtain ⟨g,hg,u,hu,e⟩ := ((C.trim U hU le).mem_support x).mp hx
  exact (C.mem_support x).mpr ⟨g,hg,u,le hu,e⟩

/-- The finite simultaneous retreat needed in each patch: all sheets of
the chosen subchart lie inside a single prescribed clopen neighborhood
of the full old class, and the new base stays in any given open patch. -/
theorem ClopenClassChart.narrow_support [ZeroDimensionalSpace X]
    {E R : Setoid X} (C : ClopenClassChart E R) {x : X} (hx : x ∈ C.base)
    (P O : Set X) (mP : IsOpen P) (mO : IsOpen O) (hxO : x ∈ O)
    (classIn : {y | E x y} ⊆ P) :
    ∃ U : Set X, ∃ hU : IsClopen U, ∃ hSub : U ⊆ C.base,
      x ∈ U ∧ U ⊆ O ∧ (C.trim U hU hSub).support ⊆ P := by
  let W : Set X := (O ∩ C.base) ∩ ⋂ g ∈ C.deck, g ⁻¹' P
  have oW : IsOpen W := by
    refine (mO.inter C.base_clopen.2).inter
      (C.deck.finite_toSet.isOpen_biInter fun g _ => mP.preimage g.continuous)
  have wX : x ∈ W := by
    refine ⟨⟨hxO,hx⟩,?_⟩
    exact mem_iInter.mpr fun g => mem_iInter.mpr fun hg =>
      classIn ((C.exactClass x hx (g x)).mpr ⟨g,hg,rfl⟩)
  obtain ⟨U,hU,xU,UW⟩ := exists_isClopen_mem_of_isOpen oW wX
  have UB : U ⊆ C.base := fun y hy => (UW hy).1.2
  refine ⟨U,hU,UB,xU,fun y hy => (UW hy).1.1,?_⟩
  intro y hy
  obtain ⟨g,hg,u,hu,e⟩ := ((C.trim U hU UB).mem_support y).mp hy
  rw [← e]
  exact mem_iInter.mp (mem_iInter.mp (UW hu).2 g) hg

#print axioms ClopenClassChart.support_saturated
#print axioms ClopenClassChart.base_exact
#print axioms ClopenClassChart.narrow_support
end InvariantsUniversality.InvariantChoice.GenericHyperfinite

namespace InvariantsUniversality.InvariantChoice.GenericHyperfinite

open Set Function Topology
open scoped Classical

variable {X : Type*} [TopologicalSpace X]

private theorem reanchor_sheet (U : Set X) (h g : X ≃ₜ X) :
    (h.symm.trans g) '' (h '' U) = g '' U := by
  ext y
  constructor
  · rintro ⟨x,⟨u,hu,rfl⟩,rfl⟩
    exact ⟨u,hu,by simp only [Homeomorph.trans_apply,h.symm_apply_apply]⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨h x,⟨x,hx,rfl⟩,by simp only [Homeomorph.trans_apply,h.symm_apply_apply]⟩

private theorem reanchor_deck_injective (h : X ≃ₜ X) :
    Injective (fun g : X ≃ₜ X => h.symm.trans g) := by
  intro p q eq
  ext x
  simpa only [Homeomorph.trans_apply,h.symm_apply_apply] using
    congrArg (fun a : X ≃ₜ X => a (h x)) eq

/-- The same actual finite charts anchored at any one of their sheets. -/
noncomputable def ClopenClassChart.reanchor {E R : Setoid X} (C : ClopenClassChart E R)
    (h : X ≃ₜ X) (hh : h ∈ C.deck) : ClopenClassChart E R where
  base := h '' C.base
  base_clopen := homeomorph_image_clopen h C.base_clopen
  deck := C.deck.image (fun g => h.symm.trans g)
  id_mem := Finset.mem_image.mpr ⟨h,hh,h.symm_trans_self⟩
  orbit := by
    intro g hg x
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hg
    have forward : R (h.symm x) x := by
      simpa only [h.apply_symm_apply] using C.orbit h hh (h.symm x)
    exact R.trans (R.symm forward) (C.orbit p hp (h.symm x))
  separated := by
    intro p hp q hq ne
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hq
    rw [reanchor_sheet,reanchor_sheet]
    exact C.separated f hf g hg (fun eq => ne (congrArg (fun d => h.symm.trans d) eq))
  exactClass := by
    intro x hx y
    obtain ⟨u,hu,rfl⟩ := hx
    have previously : E u (h u) := (C.exactClass u hu (h u)).mpr ⟨h,hh,rfl⟩
    constructor
    · intro rel
      obtain ⟨g,hg,e⟩ := (C.exactClass u hu y).mp (E.trans previously rel)
      exact ⟨h.symm.trans g,Finset.mem_image.mpr ⟨g,hg,rfl⟩,
        by simpa only [Homeomorph.trans_apply,h.symm_apply_apply] using e⟩
    · rintro ⟨g,hg,e⟩
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hg
      exact E.trans (E.symm previously) ((C.exactClass u hu y).mpr
        ⟨p,hp,by simpa only [Homeomorph.trans_apply,h.symm_apply_apply] using e⟩)

theorem ClopenClassChart.reanchor_support {E R : Setoid X} (C : ClopenClassChart E R)
    (h : X ≃ₜ X) (hh : h ∈ C.deck) :
    (C.reanchor h hh).support = C.support := by
  ext x
  simp only [ClopenClassChart.mem_support]
  constructor
  · rintro ⟨g,hg,y,hy,e⟩
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨u,hu,rfl⟩ := hy
    exact ⟨p,hp,u,hu,by simpa only [Homeomorph.trans_apply,h.symm_apply_apply] using e⟩
  · rintro ⟨g,hg,u,hu,e⟩
    exact ⟨h.symm.trans g,Finset.mem_image.mpr ⟨g,hg,rfl⟩,h u,⟨u,hu,rfl⟩,
      by simpa only [Homeomorph.trans_apply,h.symm_apply_apply] using e⟩

theorem ClopenClassChart.exists_reanchor_at {E R : Setoid X} (C : ClopenClassChart E R)
    {x : X} (hx : x ∈ C.support) :
    ∃ D : ClopenClassChart E R, x ∈ D.base ∧ D.support = C.support := by
  obtain ⟨h,hh,u,hu,e⟩ := (C.mem_support x).mp hx
  exact ⟨C.reanchor h hh,⟨u,hu,e⟩,C.reanchor_support h hh⟩

#print axioms ClopenClassChart.reanchor_support
#print axioms ClopenClassChart.exists_reanchor_at
end InvariantsUniversality.InvariantChoice.GenericHyperfinite

namespace InvariantsUniversality.InvariantChoice.GenericHyperfinite

open Set Function Topology MeasureTheory
open scoped Classical

variable {X : Type*} [TopologicalSpace X]

private theorem sheet_exists {E R : Setoid X} (C : ClopenClassChart E R) (x : C.support) :
    ∃ h ∈ C.deck, x.1 ∈ h '' C.base := by
  obtain ⟨h,hh,u,hu,e⟩ := (C.mem_support x.1).mp x.2
  exact ⟨h,hh,u,hu,e⟩

private noncomputable def sheetOfPoint {E R : Setoid X} (C : ClopenClassChart E R)
    (x : C.support) : X ≃ₜ X :=
  Classical.choose (sheet_exists C x)

private theorem sheetOfPoint_eq {E R : Setoid X} (C : ClopenClassChart E R)
    (x : C.support) {h : X ≃ₜ X} (hd : h ∈ C.deck) (hs : x.1 ∈ h '' C.base) :
    sheetOfPoint C x = h := by
  obtain ⟨inDeck,onSheet⟩ := Classical.choose_spec (sheet_exists C x)
  by_contra ne
  exact Set.disjoint_left.mp (C.separated _ inDeck _ hd ne) onSheet hs

/-- On one target sheet b(V), use g⁻¹b⁻¹ as the actual source
anchor, with identity as the irrelevant off-target default. -/
noncomputable def chartSourceAnchor {E R : Setoid X} (D : ClopenClassChart E R)
    (g : X ≃ₜ X) (x : X) : X :=
  if h : x ∈ D.support then g.symm ((sheetOfPoint D ⟨x,h⟩).symm x) else x

theorem chartSourceAnchor_on_sheet {E R : Setoid X} (D : ClopenClassChart E R)
    (g : X ≃ₜ X) {b : X ≃ₜ X} (hb : b ∈ D.deck) {v : X} (hv : v ∈ D.base) :
    chartSourceAnchor D g (b v) = g.symm v := by
  have h : b v ∈ D.support := (D.mem_support _).mpr ⟨b,hb,v,hv,rfl⟩
  rw [chartSourceAnchor,dite_eq_left h,
    sheetOfPoint_eq D ⟨b v,h⟩ hb ⟨v,hv,rfl⟩,b.symm_apply_apply]

theorem chartSourceAnchor_measurable [MeasurableSpace X] [BorelSpace X] {E R : Setoid X}
    (D : ClopenClassChart E R) (g : X ≃ₜ X) :
    Measurable (chartSourceAnchor D g) := by
  intro S mS
  have formula : chartSourceAnchor D g ⁻¹' S =
      (D.supportᶜ ∩ S) ∪ ⋃ b ∈ D.deck, (b '' D.base) ∩ (fun x => g.symm (b.symm x)) ⁻¹' S := by
    ext x
    constructor
    · intro hx
      by_cases H : x ∈ D.support
      · obtain ⟨b,hb,v,hv,rfl⟩ := (D.mem_support x).mp H
        refine Or.inr (mem_iUnion.mpr ⟨b,mem_iUnion.mpr ⟨hb,⟨⟨v,hv,rfl⟩,?_⟩⟩⟩)
        change g.symm (b.symm (b v)) ∈ S
        rw [b.symm_apply_apply]
        have hy : chartSourceAnchor D g (b v) ∈ S := hx
        rwa [chartSourceAnchor_on_sheet D g hb hv] at hy
      · exact Or.inl ⟨H,by
          change chartSourceAnchor D g x ∈ S at hx
          rwa [chartSourceAnchor,dite_eq_right H] at hx⟩
    · rintro (⟨ho,hS⟩ | hI)
      · change chartSourceAnchor D g x ∈ S
        rwa [chartSourceAnchor,dite_eq_right ho]
      · obtain ⟨b,hb0⟩ := mem_iUnion.mp hI
        obtain ⟨hb,⟨v,hv,rfl⟩,h⟩ := mem_iUnion.mp hb0
        change chartSourceAnchor D g (b v) ∈ S
        rw [chartSourceAnchor_on_sheet D g hb hv]
        simpa only [mem_preimage,b.symm_apply_apply] using h
  rw [formula]
  refine (D.support_clopen.2.measurableSet.compl.inter mS).union
    (D.deck.measurableSet_biUnion (fun b _ => ?_))
  exact (homeomorph_image_clopen b D.base_clopen).2.measurableSet.inter
    (mS.preimage (g.symm.continuous.measurable.comp b.symm.continuous.measurable))

theorem chartSourceAnchor_in_source {E R : Setoid X} (C D : ClopenClassChart E R)
    (g : X ≃ₜ X) (align : g '' C.base = D.base) {x : X} (hx : x ∈ D.support) :
    chartSourceAnchor D g x ∈ C.base := by
  obtain ⟨b,hb,v,hv,rfl⟩ := (D.mem_support x).mp hx
  rw [chartSourceAnchor_on_sheet D g hb hv]
  rw [← align] at hv
  obtain ⟨u,hu,rfl⟩ := hv
  rwa [g.symm_apply_apply]

/-- The target retraction respects and reflects the actual old target
classes, because each of the two original chart bases meets its whole
class exactly once. -/
theorem chartSourceAnchor_class_exact {E R : Setoid X} (C D : ClopenClassChart E R)
    (g : X ≃ₜ X) (align : g '' C.base = D.base)
    {x y : X} (hx : x ∈ D.support) (hy : y ∈ D.support) :
    E (chartSourceAnchor D g x) (chartSourceAnchor D g y) ↔ E x y := by
  have srcX := chartSourceAnchor_in_source C D g align hx
  have srcY := chartSourceAnchor_in_source C D g align hy
  obtain ⟨b,hb,u,hu,rfl⟩ := (D.mem_support x).mp hx
  obtain ⟨c,hc,v,hv,rfl⟩ := (D.mem_support y).mp hy
  have hxE := (D.exactClass u hu (b u)).mpr ⟨b,hb,rfl⟩
  have hyE := (D.exactClass v hv (c v)).mpr ⟨c,hc,rfl⟩
  rw [chartSourceAnchor_on_sheet D g hb hu] at srcX
  rw [chartSourceAnchor_on_sheet D g hc hv] at srcY
  rw [chartSourceAnchor_on_sheet D g hb hu,chartSourceAnchor_on_sheet D g hc hv]
  constructor
  · intro H
    have uv := g.symm.injective (C.base_exact srcX srcY H)
    have link : E u v := by simpa only [uv] using E.refl v
    exact E.trans (E.trans (E.symm hxE) link) hyE
  · intro H
    have e := D.base_exact hu hv (E.trans hxE (E.trans H (E.symm hyE)))
    simpa only [e] using E.refl (g.symm v)

#print axioms chartSourceAnchor_measurable
#print axioms chartSourceAnchor_class_exact
end InvariantsUniversality.InvariantChoice.GenericHyperfinite

namespace InvariantsUniversality.InvariantChoice.GenericHyperfinite

open Set Function Topology
open scoped Classical

variable {X : Type*} [TopologicalSpace X]

private theorem aligned_sheet_image {E R : Setoid X} (C D : ClopenClassChart E R)
    (g : X ≃ₜ X) (align : g '' C.base = D.base) (b : X ≃ₜ X) :
    (g.trans b) '' C.base = b '' D.base := by
  rw [← align,Set.image_image]
  rfl

private theorem chart_sheet_subset_support {E R : Setoid X} (C : ClopenClassChart E R)
    {b : X ≃ₜ X} (hb : b ∈ C.deck) : b '' C.base ⊆ C.support := by
  rintro _ ⟨u,hu,rfl⟩
  exact (C.mem_support _).mpr ⟨b,hb,u,hu,rfl⟩

private theorem homeomorph_trans_left_injective (g : X ≃ₜ X) :
    Injective (fun f : X ≃ₜ X => g.trans f) := by
  intro f h H
  ext x
  simpa only [Homeomorph.trans_apply,g.apply_symm_apply] using
    congrArg (fun b : X ≃ₜ X => b (g.symm x)) H

/-- The merged chart is a literal union of the two finite decks. Its
second bank is physically carried from the source base along g. -/
noncomputable def mergeClopenClassCharts {E R : Setoid X} (C D : ClopenClassChart E R)
    (g : X ≃ₜ X) (align : g '' C.base = D.base)
    (apart : Disjoint C.support D.support) (gOrbit : ∀ x, R x (g x)) :
    ClopenClassChart (patchEquiv E D.support (chartSourceAnchor D g)) R where
  base := C.base
  base_clopen := C.base_clopen
  deck := C.deck ∪ D.deck.image (fun b => g.trans b)
  id_mem := Finset.mem_union.mpr (Or.inl C.id_mem)
  orbit := by
    intro b hb x
    rcases Finset.mem_union.mp hb with hc | hd
    · exact C.orbit b hc x
    · obtain ⟨h,hh,rfl⟩ := Finset.mem_image.mp hd
      exact R.trans (gOrbit x) (D.orbit h hh (g x))
  separated := by
    intro h hh k hk ne
    rcases Finset.mem_union.mp hh with hC | hD
    · rcases Finset.mem_union.mp hk with kC | kD
      · exact C.separated h hC k kC ne
      · obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp kD
        rw [aligned_sheet_image C D g align b]
        exact apart.mono (chart_sheet_subset_support C hC) (chart_sheet_subset_support D hb)
    · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hD
      rw [aligned_sheet_image C D g align a]
      rcases Finset.mem_union.mp hk with kC | kD
      · exact apart.symm.mono (chart_sheet_subset_support D ha) (chart_sheet_subset_support C kC)
      · obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp kD
        rw [aligned_sheet_image C D g align b]
        exact D.separated a ha b hb (fun H => ne (congrArg (fun l => g.trans l) H))
  exactClass := by
    intro u hu y
    have uNo : u ∉ D.support :=
      fun h => Set.disjoint_left.mp apart (C.base_subset_support hu) h
    change E (patchRetract D.support (chartSourceAnchor D g) u)
      (patchRetract D.support (chartSourceAnchor D g) y) ↔
        ∃ h ∈ C.deck ∪ D.deck.image (fun b => g.trans b), h u = y
    rw [patchRetract,ite_eq_right uNo]
    by_cases yD : y ∈ D.support
    · obtain ⟨b,hb,v,hv,e⟩ := (D.mem_support y).mp yD
      have anch : chartSourceAnchor D g y ∈ C.base :=
        chartSourceAnchor_in_source C D g align yD
      have gU : g u ∈ D.base := align ▸ mem_image_of_mem g hu
      rw [patchRetract,ite_eq_left yD]
      constructor
      · intro h
        refine ⟨g.trans b,Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨b,hb,rfl⟩)),?_⟩
        have actual := C.base_exact hu anch h
        have anchEq : chartSourceAnchor D g y = g.symm v := e ▸ chartSourceAnchor_on_sheet D g hb hv
        rw [anchEq] at actual
        have ev : g u = v := by simpa only [g.apply_symm_apply] using congrArg g actual
        change b (g u) = y
        rwa [ev]
      · rintro ⟨h,hh,he⟩
        rcases Finset.mem_union.mp hh with hC | hD
        · have old : y ∈ C.support := (C.mem_support _).mpr ⟨h,hC,u,hu,he⟩
          exact (Set.disjoint_left.mp apart old yD).elim
        · obtain ⟨b',hb',rfl⟩ := Finset.mem_image.mp hD
          change b' (g u) = y at he
          rw [← he,chartSourceAnchor_on_sheet D g hb' gU,g.symm_apply_apply]
    · rw [patchRetract,ite_eq_right yD]
      constructor
      · intro h
        obtain ⟨b,hb,e⟩ := (C.exactClass _ hu _).mp h
        exact ⟨b,Finset.mem_union.mpr (Or.inl hb),e⟩
      · rintro ⟨h,hh,he⟩
        rcases Finset.mem_union.mp hh with hC | hD
        · exact (C.exactClass _ hu _).mpr ⟨h,hC,he⟩
        · obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hD
          have gU : g u ∈ D.base := align ▸ mem_image_of_mem g hu
          have hT : y ∈ D.support := (D.mem_support y).mpr ⟨b,hb,g u,gU,he⟩
          exact (yD hT).elim

theorem mergeClopenClassCharts_support {E R : Setoid X} (C D : ClopenClassChart E R)
    (g : X ≃ₜ X) (align : g '' C.base = D.base)
    (apart : Disjoint C.support D.support) (gOrbit : ∀ x, R x (g x)) :
    (mergeClopenClassCharts C D g align apart gOrbit).support = C.support ∪ D.support := by
  ext x
  simp only [mem_union,ClopenClassChart.mem_support]
  constructor
  · rintro ⟨h,hh,u,hu,e⟩
    rcases Finset.mem_union.mp hh with hC | hD
    · exact Or.inl ⟨h,hC,u,hu,e⟩
    · obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hD
      exact Or.inr ⟨b,hb,g u,align ▸ mem_image_of_mem g hu,e⟩
  · rintro (⟨h,hh,u,hu,e⟩ | ⟨b,hb,v,hv,e⟩)
    · exact ⟨h,Finset.mem_union.mpr (Or.inl hh),u,hu,e⟩
    · rw [← align] at hv
      obtain ⟨u,hu,rfl⟩ := hv
      exact ⟨g.trans b,Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨b,hb,rfl⟩)),u,hu,e⟩

#print axioms mergeClopenClassCharts_support
end InvariantsUniversality.InvariantChoice.GenericHyperfinite

namespace InvariantsUniversality.InvariantChoice.GenericHyperfinite

open Set Function Topology MeasureTheory
open scoped Classical

variable {X : Type*} [TopologicalSpace X]

/-- One stage of the genuine orbit approximation, with all actual
finite-class, Borel and local clopen geometry carried with it. -/
structure ClopenOrbitStage [MeasurableSpace X] (R : Setoid X) where
  equiv : Setoid X
  within : equiv ≤ R
  finite : ∀ x, {y | equiv x y}.Finite
  borel : MeasurableSet {p : X × X | equiv p.1 p.2}
  locallyCharted : ∀ x, ∃ C : ClopenClassChart equiv R, x ∈ C.base

private theorem finite_disjoint_class_separation [T1Space X] [ZeroDimensionalSpace X]
    (E : Setoid X) (hf : ∀ x, {y | E x y}.Finite) {x y : X} (different : ¬ E x y) :
    ∃ P : Set X, IsClopen P ∧ {z | E x z} ⊆ P ∧ {z | E y z} ⊆ Pᶜ := by
  let I := {z : X // E x z}
  let _ : Fintype I := (hf x).fintype
  have hClosed : IsClosed {z | E y z} := (hf y).isClosed
  have noCross (u : I) : u.1 ∈ {z | E y z}ᶜ :=
    fun hy => different (E.trans u.2 (E.symm hy))
  choose V hV uV Voutside using fun u : I =>
    exists_isClopen_mem_of_isOpen hClosed.isOpen_compl (noCross u)
  let P := ⋃ u : I, V u
  refine ⟨P,isClopen_iUnion_of_finite hV,?_,?_⟩
  · intro z hz
    exact mem_iUnion.mpr ⟨⟨z,hz⟩,uV ⟨z,hz⟩⟩
  · intro z hz hzP
    obtain ⟨u,hu⟩ := mem_iUnion.mp hzP
    exact Voutside u hu hz

private theorem patchEquiv_eq_old_off_sheets {E R : Setoid X}
    (C D : ClopenClassChart E R) (g : X ≃ₜ X) (align : g '' C.base = D.base)
    {u : X} (away : u ∉ C.support ∪ D.support) (y : X) :
    (patchEquiv E D.support (chartSourceAnchor D g)) u y ↔ E u y := by
  have notC : u ∉ C.support := fun h => away (Or.inl h)
  have notD : u ∉ D.support := fun h => away (Or.inr h)
  change E (patchRetract D.support (chartSourceAnchor D g) u)
    (patchRetract D.support (chartSourceAnchor D g) y) ↔ E u y
  rw [patchRetract,ite_eq_right notD]
  by_cases hT : y ∈ D.support
  · have old : ¬ E u y := fun h => notD ((D.support_saturated h).mpr hT)
    have hA : chartSourceAnchor D g y ∈ C.support :=
      C.base_subset_support (chartSourceAnchor_in_source C D g align hT)
    have new : ¬ E u (chartSourceAnchor D g y) :=
      fun h => notC ((C.support_saturated h).mpr hA)
    rw [patchRetract,ite_eq_left hT]
    exact ⟨fun h => (new h).elim,fun h => (old h).elim⟩
  · rw [patchRetract,ite_eq_right hT]

/-- Patch a nonempty clopen part of an actual basic neighborhood. The
other old classes are kept, and the new equivalence is still finitely
charted everywhere. -/
theorem capture_one_open_patch [T1Space X] [ZeroDimensionalSpace X]
    [MeasurableSpace X] [BorelSpace X] {R : Setoid X} (A : ClopenOrbitStage R)
    (g : X ≃ₜ X) (gOrbit : ∀ x, R x (g x)) (O : Set X) (mO : IsOpen O) (neO : O.Nonempty) :
    ∃ A' : ClopenOrbitStage R, A.equiv ≤ A'.equiv ∧
      ∃ W : Set X, IsOpen W ∧ W.Nonempty ∧ W ⊆ O ∧ ∀ w ∈ W, A'.equiv w (g w) := by
  by_cases all : ∀ x ∈ O, A.equiv x (g x)
  · exact ⟨A,le_rfl,O,mO,neO,subset_rfl,all⟩
  · push Not at all
    obtain ⟨x,hx,miss⟩ := all
    obtain ⟨C,xC⟩ := A.locallyCharted x
    obtain ⟨D,gxD⟩ := A.locallyCharted (g x)
    obtain ⟨P,pC,leftIn,rightIn⟩ := finite_disjoint_class_separation A.equiv A.finite miss
    obtain ⟨U,cU,UC,xU,UO,leftP⟩ := C.narrow_support xC P O pC.2 mO hx leftIn
    obtain ⟨V,cV,VD,gxV,_,rightP⟩ :=
      D.narrow_support gxD Pᶜ univ pC.compl.2 isOpen_univ (Set.mem_univ _) rightIn
    let W := U ∩ g ⁻¹' V
    have cW : IsClopen W := cU.inter (cV.preimage g.continuous)
    have xW : x ∈ W := ⟨xU,gxV⟩
    have WO : W ⊆ O := inter_subset_left.trans UO
    let W' := g '' W
    have cW' : IsClopen W' := homeomorph_image_clopen g cW
    have WW' : W' ⊆ V := by
      rintro _ ⟨z,hz,rfl⟩
      exact hz.2
    let CS := C.trim W cW (inter_subset_left.trans UC)
    let DS := D.trim W' cW' (WW'.trans VD)
    have align : g '' CS.base = DS.base := rfl
    have CP : CS.support ⊆ P := by
      intro z hz
      obtain ⟨b,hb,u,hu,e⟩ := (CS.mem_support z).mp hz
      exact leftP (((C.trim U cU UC).mem_support z).mpr ⟨b,hb,u,hu.1,e⟩)
    have DP : DS.support ⊆ Pᶜ := by
      intro z hz
      obtain ⟨b,hb,u,hu,e⟩ := (DS.mem_support z).mp hz
      exact rightP (((D.trim V cV VD).mem_support z).mpr ⟨b,hb,u,WW' hu,e⟩)
    have apart : Disjoint CS.support DS.support :=
      Set.disjoint_left.mpr fun z hc hd => DP hd (CP hc)
    let f := chartSourceAnchor DS g
    have targetOut (z : X) (hz : z ∈ DS.support) : f z ∉ DS.support :=
      fun h => Set.disjoint_left.mp apart
        (CS.base_subset_support (chartSourceAnchor_in_source CS DS g align hz)) h
    have targetMatch (z : X) (hz : z ∈ DS.support) (v : X) (hv : v ∈ DS.support) :
        A.equiv (f z) (f v) ↔ A.equiv z v :=
      chartSourceAnchor_class_exact CS DS g align hz hv
    have inOrbit (z : X) (hz : z ∈ DS.support) : R z (f z) := by
      obtain ⟨b,hb,v,hv,rfl⟩ := (DS.mem_support z).mp hz
      rw [show f (b v) = g.symm v from chartSourceAnchor_on_sheet DS g hb hv]
      have first : R (g.symm v) v := by simpa only [g.apply_symm_apply] using gOrbit (g.symm v)
      exact R.symm (R.trans first (DS.orbit b hb v))
    let N := patchEquiv A.equiv DS.support f
    let whole := mergeClopenClassCharts CS DS g align apart gOrbit
    have wholeEq : whole.support = CS.support ∪ DS.support :=
      mergeClopenClassCharts_support CS DS g align apart gOrbit
    have charted (z : X) : ∃ K : ClopenClassChart N R, z ∈ K.base := by
      by_cases zM : z ∈ CS.support ∪ DS.support
      · obtain ⟨K,hK,_⟩ := whole.exists_reanchor_at (wholeEq.symm ▸ zM)
        exact ⟨K,hK⟩
      · obtain ⟨J,zJ⟩ := A.locallyCharted z
        let Z := J.base ∩ (CS.support ∪ DS.support)ᶜ
        have cZ : IsClopen Z :=
          J.base_clopen.inter (CS.support_clopen.union DS.support_clopen).compl
        let K := J.trim Z cZ inter_subset_left
        refine ⟨⟨K.base,K.base_clopen,K.deck,K.id_mem,K.orbit,K.separated,?_⟩,⟨zJ,zM⟩⟩
        intro u hu v
        exact (patchEquiv_eq_old_off_sheets CS DS g align hu.2 v).trans (K.exactClass u hu v)
    let A' : ClopenOrbitStage R :=
      ⟨N,patchEquiv_stays_in_orbit A.equiv R DS.support f A.within inOrbit,
        patchEquiv_finite A.equiv DS.support f DS.support_saturated targetOut targetMatch A.finite,
        patchEquiv_borel A.equiv DS.support f A.borel DS.support_clopen.2.measurableSet
          (chartSourceAnchor_measurable DS g),charted⟩
    refine ⟨A',patchEquiv_old_le A.equiv DS.support f DS.support_saturated
      (fun z hz v hv H => (targetMatch z hz v hv).mpr H),
      W,cW.2,⟨x,xW⟩,WO,?_⟩
    intro u hu
    have gU : g u ∈ DS.base := ⟨u,hu,rfl⟩
    have ht : g u ∈ DS.support := DS.base_subset_support gU
    have hn : u ∉ DS.support :=
      fun H => Set.disjoint_left.mp apart (CS.base_subset_support hu) H
    have e : f (g u) = g.symm (g u) :=
      chartSourceAnchor_on_sheet DS g DS.id_mem gU
    change A.equiv (patchRetract DS.support f u) (patchRetract DS.support f (g u))
    simpa only [patchRetract,ite_eq_right hn,ite_eq_left ht,e,g.symm_apply_apply] using A.equiv.refl u

#print axioms capture_one_open_patch
end InvariantsUniversality.InvariantChoice.GenericHyperfinite

namespace InvariantsUniversality.InvariantChoice.GenericHyperfinite

open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Classical

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
variable [BorelSpace X] [T2Space X] [SecondCountableTopology X] [ZeroDimensionalSpace X]

/-- Begin with literal singleton classes, already clopen-charted. -/
private def identityOrbitStage (R : Setoid X) : ClopenOrbitStage R where
  equiv := Setoid.ker id
  within := Setoid.le_def.mpr fun {x y} h => by
    change x = y at h
    subst y
    exact R.refl x
  finite := fun x => (finite_singleton x).subset fun y h => (show x = y from h).symm
  borel := measurableSet_eq_fun measurable_fst measurable_snd
  locallyCharted := fun x =>
    ⟨⟨univ,isClopen_univ,{Homeomorph.refl X},Finset.mem_singleton_self _,
      fun g hg u => by rw [Finset.mem_singleton.mp hg]; exact R.refl _,
      fun h hh k hk ne => (ne ((Finset.mem_singleton.mp hh).trans
        (Finset.mem_singleton.mp hk).symm)).elim,
      fun u _ v => ⟨fun h => ⟨_,Finset.mem_singleton_self _,h⟩,
        fun ⟨g,hg,eq⟩ => by rwa [Finset.mem_singleton.mp hg] at eq⟩⟩,Set.mem_univ x⟩

private noncomputable def advanceByScheduledPair {R : Setoid X}
    (g : ℕ → X ≃ₜ X) (gOrbit : ∀ n x, R x (g n x))
    (basis : ℕ → Set X) (oBasis : ∀ i, IsOpen (basis i))
    (stage : ClopenOrbitStage R) (n : ℕ) : ClopenOrbitStage R :=
  let p := n.unpair
  if H : (basis p.2).Nonempty then
    Classical.choose (capture_one_open_patch stage (g p.1) (gOrbit p.1) (basis p.2) (oBasis p.2) H)
  else stage

omit [SecondCountableTopology X] in
private theorem advanceByScheduledPair_le {R : Setoid X}
    (g : ℕ → X ≃ₜ X) (gOrbit : ∀ n x, R x (g n x))
    (basis : ℕ → Set X) (oBasis : ∀ i, IsOpen (basis i))
    (stage : ClopenOrbitStage R) (n : ℕ) :
    stage.equiv ≤ (advanceByScheduledPair g gOrbit basis oBasis stage n).equiv := by
  unfold advanceByScheduledPair
  dsimp only
  split
  · exact (Classical.choose_spec (capture_one_open_patch stage (g n.unpair.1)
      (gOrbit n.unpair.1) (basis n.unpair.2) (oBasis n.unpair.2) (by assumption))).1
  · exact le_rfl

omit [SecondCountableTopology X] in
private theorem advanceByScheduledPair_captures {R : Setoid X}
    (g : ℕ → X ≃ₜ X) (gOrbit : ∀ n x, R x (g n x))
    (basis : ℕ → Set X) (oBasis : ∀ i, IsOpen (basis i))
    (stage : ClopenOrbitStage R) (i j : ℕ) (ok : (basis j).Nonempty) :
    ∃ W : Set X, IsOpen W ∧ W.Nonempty ∧ W ⊆ basis j ∧
      ∀ w ∈ W, (advanceByScheduledPair g gOrbit basis oBasis stage (Nat.pair i j)).equiv w (g i w) := by
  have atPair : advanceByScheduledPair g gOrbit basis oBasis stage (Nat.pair i j) =
      Classical.choose (capture_one_open_patch stage (g i) (gOrbit i) (basis j) (oBasis j) ok) := by
    change
      (if H : (basis (Nat.pair i j).unpair.2).Nonempty then
        Classical.choose (capture_one_open_patch stage (g (Nat.pair i j).unpair.1)
          (gOrbit (Nat.pair i j).unpair.1) (basis (Nat.pair i j).unpair.2)
          (oBasis (Nat.pair i j).unpair.2) H)
      else stage) = _
    rw [Nat.unpair_pair,dite_eq_left ok]
  rw [atPair]
  exact (Classical.choose_spec (capture_one_open_patch stage (g i)
    (gOrbit i) (basis j) (oBasis j) ok)).2

/-- Every orbit relation explicitly enumerated by actual homeomorphisms
has a residual Borel hyperfinite restriction in a zero-dimensional
second countable Hausdorff space. The proof uses concrete finite-stage
relations, not a general generic orbit equivalence theorem. -/
theorem residual_hyperfinite_of_homeomorphism_enumeration {R : Setoid X}
    (g : ℕ → X ≃ₜ X) (gOrbit : ∀ n x, R x (g n x))
    (gCover : ∀ x y, R x y → ∃ n, g n x = y)
    (basis : ℕ → Set X) (hBasis : IsTopologicalBasis (range basis)) :
    ∃ D : Set X, MeasurableSet D ∧ D ∈ residual X ∧
      DJK.Hyperfinite (Setoid.comap (Subtype.val : D → X) R) := by
  let oBasis (i : ℕ) : IsOpen (basis i) := hBasis.isOpen ⟨i,rfl⟩
  let stages : ℕ → ClopenOrbitStage R :=
    Nat.rec (identityOrbitStage R) (fun n old => advanceByScheduledPair g gOrbit basis oBasis old n)
  have go (n : ℕ) : (stages n).equiv ≤ (stages (n+1)).equiv :=
    advanceByScheduledPair_le g gOrbit basis oBasis (stages n) n
  have monotoneStages : Monotone (fun n => (stages n).equiv) := monotone_nat_of_le_succ go
  let good (i : ℕ) : Set X := ⋃ n : ℕ, interior {x | (stages n).equiv x (g i x)}
  have goodOpen (i : ℕ) : IsOpen (good i) := isOpen_iUnion (fun _ => isOpen_interior)
  have goodDense (i : ℕ) : Dense (good i) := by
    apply dense_iff_inter_open.mpr
    intro U Uopen Uexists
    obtain ⟨x,xU⟩ := Uexists
    obtain ⟨V,⟨j,rfl⟩,xV,VU⟩ := hBasis.exists_subset_of_mem_open xU Uopen
    let k := Nat.pair i j
    obtain ⟨W,Wo,⟨w,wW⟩,WV,grab⟩ :=
      advanceByScheduledPair_captures g gOrbit basis oBasis (stages k) i j ⟨x,xV⟩
    refine ⟨w,VU (WV wW), mem_iUnion.mpr ⟨k+1,?_⟩⟩
    exact interior_maximal (fun z hz => grab z hz) Wo wW
  let D : Set X := ⋂ i : ℕ, good i
  have mD : MeasurableSet D := MeasurableSet.iInter (fun i => (goodOpen i).measurableSet)
  have dD : D ∈ residual X := countable_iInter_mem.mpr
    (fun i => residual_of_dense_open (goodOpen i) (goodDense i))
  let F (n : ℕ) : Setoid D := Setoid.comap Subtype.val (stages n).equiv
  have monoF : Monotone F := fun _ _ h => Setoid.comap_monotone _ (monotoneStages h)
  have borelF (n : ℕ) : MeasurableSet {p : D × D | F n p.1 p.2} :=
    (stages n).borel.preimage
      ((measurable_subtype_coe.comp measurable_fst).prodMk (measurable_subtype_coe.comp measurable_snd))
  have finiteF (n : ℕ) (x : D) : {y | F n x y}.Finite :=
    Set.Finite.preimage Subtype.val_injective.injOn ((stages n).finite x.1)
  refine ⟨D,mD,dD,F,monoF,borelF,finiteF,fun x y => ⟨?_,?_⟩⟩
  · intro h
    obtain ⟨i,eq⟩ := gCover x.1 y.1 h
    obtain ⟨n,inside⟩ := mem_iUnion.mp (mem_iInter.mp x.2 i)
    have hxy := interior_subset inside
    rw [mem_ofPred_eq,eq] at hxy
    exact ⟨n,hxy⟩
  · rintro ⟨n,h⟩
    exact (Setoid.le_def.mp (stages n).within) h

#print axioms residual_hyperfinite_of_homeomorphism_enumeration
end InvariantsUniversality.InvariantChoice.GenericHyperfinite


namespace InvariantsUniversality.InvariantChoice.GenericHyperfinite

open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Classical

variable {X Y : Type*}
variable [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
variable [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Outer enlargement retains meagerness. Only true closed nowhere dense
sets from the actual residual filter enter the hull. -/
theorem measurable_meagre_hull {A : Set X} (hA : IsMeagre A) :
    ∃ B : Set X, A ⊆ B ∧ IsMeagre B ∧ MeasurableSet B := by
  obtain ⟨S,ns,cs,covers⟩ := isMeagre_iff_countable_union_isNowhereDense.mp hA
  let C : Set (Set X) := closure '' S
  have dc : ∀ W ∈ C, IsNowhereDense W := by
    rintro W ⟨Z,hZ,rfl⟩
    exact (ns _ hZ).closure
  have mc : ∀ W ∈ C, MeasurableSet W := by
    rintro W ⟨Z,hZ,rfl⟩
    exact isClosed_closure.measurableSet
  have cc : C.Countable := cs.image closure
  have sCov : ⋃₀ S ⊆ ⋃₀ C := by
    intro x hx
    obtain ⟨W,hW,hxW⟩ := mem_sUnion.mp hx
    exact mem_sUnion.mpr ⟨closure W,mem_image_of_mem closure hW,subset_closure hxW⟩
  exact ⟨⋃₀ C,covers.trans sCov,
    isMeagre_iff_countable_union_isNowhereDense.mpr ⟨C,dc,cc,subset_rfl⟩,
    MeasurableSet.sUnion cc mc⟩

/-- A nonmeagre Borel set is locally residual on some nonempty member
of the fixed countable basis. The residuality is measured as an ambient
meagre difference, so no relative-category transfer is hidden here. -/
theorem nonmeagre_borel_locally_residual
    (basis : ℕ → Set Y) (hb : IsTopologicalBasis (range basis))
    {A : Set Y} (mA : MeasurableSet A) (hA : ¬ IsMeagre A) :
    ∃ n, (basis n).Nonempty ∧ IsMeagre (basis n \ A) := by
  obtain ⟨U,hU,eqU⟩ := mA.residualEq_isOpen
  have U_ne : U.Nonempty := by
    by_contra nu
    have he : U = ∅ := Set.not_nonempty_iff_eq_empty.mp nu
    apply hA
    unfold IsMeagre
    filter_upwards [eqU.mem_iff] with x hx
    exact fun h => (show x ∈ (∅ : Set Y) from he ▸ hx.mp h).elim
  obtain ⟨x,xU⟩ := U_ne
  obtain ⟨V,⟨n,rfl⟩,xV,sub⟩ := hb.exists_subset_of_mem_open xU hU
  refine ⟨n,⟨x,xV⟩,?_⟩
  unfold IsMeagre
  filter_upwards [eqU.mem_iff] with y h
  exact fun hy => hy.2 (h.mpr (sub hy.1))

/-- A single partial injective Borel chart is made nonsingular by
deleting one actual meagre Borel subset of its raw input carrier.
The range need not be topologically open. -/
theorem partial_borel_chart_remove_meagre_sources [BaireSpace Y]
    (basis : ℕ → Set Y) (hb : IsTopologicalBasis (range basis))
    (D : Set X) (f : D → Y) (bf : MeasurableEmbedding f) :
    ∃ M : Set X, MeasurableSet M ∧ IsMeagre M ∧
      ∀ B : Set X, B ⊆ Mᶜ → IsMeagre B →
        IsMeagre (f '' (Subtype.val ⁻¹' B)) := by
  let image (B : Set X) := f '' (Subtype.val ⁻¹' B)
  let admissible (n : ℕ) (A : Set X) : Prop :=
    MeasurableSet A ∧ IsMeagre A ∧ IsMeagre (basis n \ image A)
  let C (n : ℕ) : Set X :=
    if h : ∃ A, admissible n A then Classical.choose h else ∅
  have mC (n : ℕ) : MeasurableSet (C n) := by
    by_cases h : ∃ A, admissible n A
    · simpa only [C,dite_eq_left h] using (Classical.choose_spec h).1
    · simp only [C,dite_eq_right h,MeasurableSet.empty]
  have nullC (n : ℕ) : IsMeagre (C n) := by
    by_cases h : ∃ A, admissible n A
    · simpa only [C,dite_eq_left h] using (Classical.choose_spec h).2.1
    · simp only [C,dite_eq_right h,IsMeagre.empty]
  let M : Set X := ⋃ n, C n
  refine ⟨M,MeasurableSet.iUnion mC,isMeagre_iUnion nullC,fun B safe b0 => ?_⟩
  obtain ⟨Q,bQ,q0,mQ⟩ := measurable_meagre_hull b0
  let B' := Q \ M
  have large : B ⊆ B' := fun x hx => ⟨bQ hx,safe hx⟩
  have mB' : MeasurableSet B' := mQ.diff (MeasurableSet.iUnion mC)
  have b'0 : IsMeagre B' := q0.mono sdiff_subset
  suffices IsMeagre (image B') from this.mono (image_mono (preimage_mono large))
  by_contra notNull
  have imgBorel : MeasurableSet (image B') :=
    bf.measurableSet_image.mpr (mB'.preimage measurable_subtype_coe)
  obtain ⟨n,hne,bad⟩ := nonmeagre_borel_locally_residual basis hb imgBorel notNull
  have has : ∃ A, admissible n A := ⟨B',mB',b'0,bad⟩
  have chosen : IsMeagre (basis n \ image (C n)) := by
    simpa only [C,dite_eq_left has] using (Classical.choose_spec has).2.2
  have disj : Disjoint (image B') (image (C n)) := by
    apply Set.disjoint_left.mpr
    rintro y ⟨u,hu,eq⟩ ⟨v,hv,ev⟩
    have same : u = v := bf.injective (eq.trans ev.symm)
    have hu' : u.val ∉ M := hu.2
    exact hu' (mem_iUnion.mpr ⟨n,by rwa [same]⟩)
  have small : IsMeagre (basis n) := by
    apply (bad.union chosen).mono
    intro y hy
    by_cases h : y ∈ image B'
    · exact Or.inr ⟨hy,fun k => Set.disjoint_left.mp disj h k⟩
    · exact Or.inl ⟨hy,h⟩
  exact (not_isMeagre_of_isOpen (hb.isOpen ⟨n,rfl⟩) hne) small

#print axioms partial_borel_chart_remove_meagre_sources
end InvariantsUniversality.InvariantChoice.GenericHyperfinite

namespace InvariantsUniversality.InvariantChoice.GenericHyperfinite

open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Classical

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]

/-- Actual countably many partial Borel self-embeddings covering the
arbitrary true countable relation, not an assumed countable group action. -/
structure MeasurableClassCharts (E : Setoid X) where
  domain : ℕ → Set X
  domain_borel : ∀ n, MeasurableSet (domain n)
  map : ∀ n, domain n → X
  embedding : ∀ n, MeasurableEmbedding (map n)
  within : ∀ n u, E u.1 (map n u)
  covers : ∀ x y, E x y → ∃ n, ∃ hx : x ∈ domain n, map n ⟨x,hx⟩ = y

/-- From one actual class enumerator, combine a forward and a reverse
index. The reverse index gives injectivity on the partial domain. -/
theorem measurableClassCharts_of_countable_borel (E : Setoid X)
    (mE : MeasurableSet {p : X × X | E p.1 p.2})
    (count : ∀ x, {y | E x y}.Countable) :
    Nonempty (MeasurableClassCharts E) := by
  obtain ⟨e,me,re⟩ := LusinNovikov.exists_total_borel_enumerator mE count
    (fun x => ⟨x,E.refl x⟩)
  let D (n : ℕ) : Set X := {x | e n.unpair.2 (e n.unpair.1 x) = x}
  have mD (n : ℕ) : MeasurableSet (D n) :=
    measurableSet_eq_fun ((me n.unpair.2).comp (me n.unpair.1)) measurable_id
  let f (n : ℕ) (x : D n) : X := e n.unpair.1 x.1
  have embed (n : ℕ) : MeasurableEmbedding (f n) := by
    let _ : StandardBorelSpace (D n) := (mD n).standardBorel
    apply Measurable.measurableEmbedding ((me n.unpair.1).comp measurable_subtype_coe)
    intro x y h
    apply Subtype.ext
    have ex : e n.unpair.2 (e n.unpair.1 x.1) = x.1 := x.2
    have ey : e n.unpair.2 (e n.unpair.1 y.1) = y.1 := y.2
    exact ex.symm.trans ((congrArg (e n.unpair.2) h).trans ey)
  refine ⟨⟨D,mD,f,embed,fun n x => (re _ _).mpr ⟨n.unpair.1,rfl⟩,?_⟩⟩
  intro x y xy
  obtain ⟨i,hi⟩ := (re x y).mp xy
  obtain ⟨j,hj⟩ := (re y x).mp (E.symm xy)
  have hx : x ∈ D (Nat.pair i j) := by
    change e (Nat.pair i j).unpair.2 (e (Nat.pair i j).unpair.1 x) = x
    simp only [Nat.unpair_pair,hi,hj]
  exact ⟨Nat.pair i j,hx,by simpa only [f,Nat.unpair_pair] using hi⟩

/-- The actual equivalence saturation, with no closure/regularity assumed
of its input set. -/
def classSaturate (E : Setoid X) (S : Set X) : Set X :=
  {y | ∃ x ∈ S, E x y}

variable [TopologicalSpace X] [BorelSpace X] [BaireSpace X]

/-- A single genuine dense Gδ on which every meagre input has ambient
meagre equivalence saturation. This is the actual nonsingularity needed
before involutions can be made continuous. -/
theorem countable_borel_equiv_residual_nonsingular
    (basis : ℕ → Set X) (hb : IsTopologicalBasis (range basis)) (E : Setoid X)
    (mE : MeasurableSet {p : X × X | E p.1 p.2})
    (count : ∀ x, {y | E x y}.Countable) :
    ∃ U : Set X, IsGδ U ∧ Dense U ∧
      ∀ S : Set X, S ⊆ U → IsMeagre S → IsMeagre (classSaturate E S) := by
  obtain ⟨C⟩ := measurableClassCharts_of_countable_borel E mE count
  choose M hM using fun n =>
    partial_borel_chart_remove_meagre_sources basis hb (C.domain n) (C.map n) (C.embedding n)
  let B : Set X := ⋃ n : ℕ, M n
  have b0 : IsMeagre B := isMeagre_iUnion (fun n => (hM n).2.1)
  have full : Bᶜ ∈ residual X := b0
  obtain ⟨U,subU,gU,dU⟩ := mem_residual.mp full
  refine ⟨U,gU,dU,fun S Ssub S0 => ?_⟩
  have exclude (n : ℕ) : S ⊆ (M n)ᶜ := by
    intro x hx bad
    exact subU (Ssub hx) (mem_iUnion.mpr ⟨n,bad⟩)
  have each (n : ℕ) : IsMeagre (C.map n '' (Subtype.val ⁻¹' S)) := (hM n).2.2 S (exclude n) S0
  have inclusion : classSaturate E S ⊆ ⋃ n : ℕ, C.map n '' (Subtype.val ⁻¹' S) := by
    rintro y ⟨x,hx,hxy⟩
    obtain ⟨n,hn,eq⟩ := C.covers x y hxy
    exact mem_iUnion.mpr ⟨n,⟨⟨x,hn⟩,hx,eq⟩⟩
  exact (isMeagre_iUnion each).mono inclusion

#print axioms measurableClassCharts_of_countable_borel
#print axioms countable_borel_equiv_residual_nonsingular
end InvariantsUniversality.InvariantChoice.GenericHyperfinite

namespace InvariantsUniversality.InvariantChoice.GenericHyperfinite

open Set Function Filter Topology MeasureTheory
open scoped Classical

variable {X : Type*} [MeasurableSpace X]

/-- A disjoint Borel partial isomorphism extends by swapping its two
original sheets, and is the identity elsewhere. -/
theorem measurable_involution_swapping_chart (E : Setoid X) {S : Set X}
    (mS : MeasurableSet S) (f : S → X) (emb : MeasurableEmbedding f)
    (disjoint : Disjoint S (range f)) (within : ∀ x, E x.1 (f x)) :
    ∃ θ : X → X, Measurable θ ∧ Involutive θ ∧
      (∀ x, E x (θ x)) ∧ ∀ x : S, θ x.1 = f x := by
  let T := range f
  let back (y : T) : X := (rangeSplitting f y).1
  have mT : MeasurableSet T := emb.measurableSet_range
  have mBack : Measurable back := measurable_subtype_coe.comp emb.measurable_rangeSplitting
  let θ (x : X) : X :=
    if hx : x ∈ S then f ⟨x,hx⟩ else if hy : x ∈ T then back ⟨x,hy⟩ else x
  have forward (x : S) : θ x.1 = f x := by
    simp only [θ,dite_eq_left x.2]
  have backward (y : T) : θ y.1 = back y := by
    have hn : y.1 ∉ S := fun hx => Set.disjoint_left.mp disjoint hx y.2
    simp only [θ,dite_eq_right hn,dite_eq_left y.2]
  have outside {x : X} (hs : x ∉ S) (ht : x ∉ T) : θ x = x := by
    simp only [θ,dite_eq_right hs,dite_eq_right ht]
  have fromBack (y : T) : f (rangeSplitting f y) = y.1 := apply_rangeSplitting f y
  have toBack (x : S) : back (rangeFactorization f x) = x.1 := by
    exact congrArg Subtype.val ((rightInverse_rangeSplitting emb.injective) x)
  have mθ : Measurable θ := by
    intro Q mQ
    have pre : θ ⁻¹' Q =
        (Subtype.val : S → X) '' (f ⁻¹' Q) ∪
        (Subtype.val : T → X) '' (back ⁻¹' Q) ∪ ((S ∪ T)ᶜ ∩ Q) := by
      ext x
      constructor
      · intro h
        by_cases hS : x ∈ S
        · refine Or.inl (Or.inl ⟨⟨x,hS⟩,?_,rfl⟩)
          change θ x ∈ Q at h
          rwa [forward ⟨x,hS⟩] at h
        · by_cases hT : x ∈ T
          · refine Or.inl (Or.inr ⟨⟨x,hT⟩,?_,rfl⟩)
            change θ x ∈ Q at h
            rwa [backward ⟨x,hT⟩] at h
          · exact Or.inr ⟨fun ht => ht.elim hS hT,by simpa only [mem_preimage,outside hS hT] using h⟩
      · rintro ((⟨u,hu,rfl⟩ | ⟨u,hu,rfl⟩) | ⟨h,hQ⟩)
        · simpa only [mem_preimage,forward] using hu
        · simpa only [mem_preimage,backward] using hu
        · simpa only [mem_preimage,outside (fun hs => h (Or.inl hs)) (fun ht => h (Or.inr ht))] using hQ
    rw [pre]
    exact (((MeasurableEmbedding.subtype_coe mS).measurableSet_image.mpr (emb.measurable mQ)).union
      ((MeasurableEmbedding.subtype_coe mT).measurableSet_image.mpr (mBack mQ))).union
        ((mS.union mT).compl.inter mQ)
  refine ⟨θ,mθ,?_,?_,forward⟩
  · intro x
    by_cases hs : x ∈ S
    · rw [forward ⟨x,hs⟩]
      change θ (rangeFactorization f ⟨x,hs⟩).1 = x
      rw [backward,toBack]
    · by_cases ht : x ∈ T
      · rw [backward ⟨x,ht⟩]
        change θ (rangeSplitting f ⟨x,ht⟩).1 = x
        rw [forward,fromBack]
      · rw [outside hs ht,outside hs ht]
  · intro x
    by_cases hs : x ∈ S
    · rw [forward ⟨x,hs⟩]
      exact within ⟨x,hs⟩
    · by_cases ht : x ∈ T
      · rw [backward ⟨x,ht⟩]
        have yes := E.symm (within (rangeSplitting f ⟨x,ht⟩))
        change E (f (rangeSplitting f ⟨x,ht⟩)) (back ⟨x,ht⟩) at yes
        simpa only [fromBack] using yes
      · simpa only [outside hs ht] using E.refl x

#print axioms measurable_involution_swapping_chart
end InvariantsUniversality.InvariantChoice.GenericHyperfinite

namespace InvariantsUniversality.InvariantChoice.GenericHyperfinite

open Set Function Filter Topology MeasureTheory
open scoped Classical

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]

/-- A countable *direct* cover of an equivalence by genuine Borel
involutions, including identity. No group presentation is assumed. -/
structure BorelInvolutions (E : Setoid X) where
  act : ℕ → X → X
  measured : ∀ n, Measurable (act n)
  twice : ∀ n, Involutive (act n)
  within : ∀ n x, E x (act n x)
  covers : ∀ x y, E x y → ∃ n, act n x = y

private theorem one_separated_chart_swap {E : Setoid X}
    (C : MeasurableClassCharts E) (code : X → ℕ → Bool) (mc : Measurable code)
    (n j : ℕ) (b : Bool) :
    ∃ θ : X → X, Measurable θ ∧ Involutive θ ∧ (∀ x, E x (θ x)) ∧
      ∀ x : C.domain n, code x.1 j = b → code (C.map n x) j ≠ b → θ x.1 = C.map n x := by
  let slot (x : X) := code x j
  have ms : Measurable slot := (measurable_pi_apply j).comp mc
  let A : Set (C.domain n) := {x | slot x.1 = b ∧ slot (C.map n x) ≠ b}
  have mA : MeasurableSet A :=
    (measurableSet_eq_fun (ms.comp measurable_subtype_coe) measurable_const).inter
      (measurableSet_eq_fun (ms.comp (C.embedding n).measurable) measurable_const).compl
  let B : Set X := (Subtype.val : C.domain n → X) '' A
  have mB : MeasurableSet B :=
    (MeasurableEmbedding.subtype_coe (C.domain_borel n)).measurableSet_image.mpr mA
  have memD (x : B) : x.1 ∈ C.domain n := by
    obtain ⟨u,_,e⟩ := x.2
    exact e ▸ u.2
  let incl (x : B) : C.domain n := ⟨x.1,memD x⟩
  let f (x : B) := C.map n (incl x)
  have mf : Measurable f :=
    (C.embedding n).measurable.comp measurable_subtype_coe.subtype_mk
  have fEmb : MeasurableEmbedding f := by
    let _ : StandardBorelSpace B := mB.standardBorel
    refine mf.measurableEmbedding fun x y h => ?_
    exact Subtype.ext (congrArg (fun u : C.domain n => u.1) ((C.embedding n).injective h))
  have includeA (x : B) : incl x ∈ A := by
    obtain ⟨u,hu,e⟩ := x.2
    have eq : incl x = u := Subtype.ext e.symm
    exact eq.symm ▸ hu
  have apart : Disjoint B (range f) := by
    apply Set.disjoint_left.mpr
    rintro y yB ⟨x,ex⟩
    have src : slot y = b := (includeA ⟨y,yB⟩).1
    have target : slot (f x) ≠ b := (includeA x).2
    exact target (ex.symm ▸ src)
  obtain ⟨θ,mθ,twice,within,atSource⟩ := measurable_involution_swapping_chart E mB f fEmb apart
    (fun x => C.within n (incl x))
  refine ⟨θ,mθ,twice,within,fun x hx hy => ?_⟩
  let u : B := ⟨x.1,⟨x,⟨hx,hy⟩,rfl⟩⟩
  exact (atSource u).trans (congrArg (C.map n) (Subtype.ext rfl : incl u = x))

theorem borelInvolutions_of_countable_borel (E : Setoid X)
    (mE : MeasurableSet {p : X × X | E p.1 p.2})
    (count : ∀ x, {y | E x y}.Countable) :
    Nonempty (BorelInvolutions E) := by
  obtain ⟨C⟩ := measurableClassCharts_of_countable_borel E mE count
  obtain ⟨code,mc,ic⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  let K := ℕ × ℕ × Bool
  choose θ mθ twice within exactOn using fun p : K =>
    one_separated_chart_swap C code mc p.1 p.2.1 p.2.2
  let idx (n : ℕ) : K := (Encodable.decode (α := K) n).getD (0,0,false)
  have onto : Surjective idx := fun p => ⟨Encodable.encode p,by simp [idx]⟩
  let act : ℕ → X → X
    | 0 => id
    | n+1 => θ (idx n)
  refine ⟨⟨act,?_,?_,?_,?_⟩⟩
  · intro n
    cases n with
    | zero => exact measurable_id
    | succ n => exact mθ _
  · intro n
    cases n with
    | zero => exact fun _ => rfl
    | succ n => exact twice _
  · intro n x
    cases n with
    | zero => exact E.refl x
    | succ n => exact within _ x
  · intro x y xy
    by_cases same : x = y
    · exact ⟨0,same⟩
    · obtain ⟨n,hn,forward⟩ := C.covers x y xy
      have bit : ∃ j, code x j ≠ code y j := by
        by_contra! H
        exact same (ic (funext H))
      obtain ⟨j,hj⟩ := bit
      obtain ⟨k,hk⟩ := onto (n,j,code x j)
      refine ⟨k+1,?_⟩
      change θ (idx k) x = y
      rw [hk,← forward]
      exact exactOn (n,j,code x j) ⟨x,hn⟩ rfl (by simpa only [forward] using (Ne.symm hj))

#print axioms borelInvolutions_of_countable_borel
end InvariantsUniversality.InvariantChoice.GenericHyperfinite

namespace InvariantsUniversality.InvariantChoice.GenericHyperfinite

open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Classical

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
variable [BaireSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- All countably many actual Borel charts are continuous on one genuine
dense Gδ restriction. This does not yet assert the restriction invariant. -/
theorem common_residual_continuousOn (basis : ℕ → Set Y)
    (hBasis : IsTopologicalBasis (range basis)) (f : ℕ → X → Y) (mf : ∀ n, Measurable (f n)) :
    ∃ D : Set X, IsGδ D ∧ Dense D ∧ ∀ n, ContinuousOn (f n) D := by
  have basisPreBorel (n i : ℕ) : MeasurableSet (f n ⁻¹' basis i) :=
    (mf n) ((hBasis.isOpen ⟨i,rfl⟩).measurableSet)
  choose V oV eV using fun n i => (basisPreBorel n i).residualEq_isOpen
  have event (n i : ℕ) : {x | (x ∈ f n ⁻¹' basis i ↔ x ∈ V n i)} ∈ residual X :=
    (eV n i).mem_iff
  let Full : Set X := ⋂ n : ℕ, ⋂ i : ℕ, {x | x ∈ f n ⁻¹' basis i ↔ x ∈ V n i}
  have full : Full ∈ residual X := countable_iInter_mem.mpr
    (fun n => countable_iInter_mem.mpr (event n))
  obtain ⟨D,Dsub,gD,dD⟩ := mem_residual.mp full
  refine ⟨D,gD,dD,fun n => hBasis.continuousOn_iff.mpr ?_⟩
  intro U hU
  obtain ⟨i,rfl⟩ := hU
  refine ⟨V n i,oV n i,?_⟩
  ext x
  by_cases hx : x ∈ D
  · have eq := mem_iInter.mp (mem_iInter.mp (Dsub hx) n) i
    change (x ∈ f n ⁻¹' basis i ∧ x ∈ D) ↔ (x ∈ V n i ∧ x ∈ D)
    exact and_congr_left (fun _ => eq)
  · simp only [mem_inter_iff,hx,and_false]

#print axioms common_residual_continuousOn
end InvariantsUniversality.InvariantChoice.GenericHyperfinite

namespace InvariantsUniversality.InvariantChoice.GenericHyperfinite

open Set Function Filter Topology TopologicalSpace
open scoped Classical

variable {X : Type*} [TopologicalSpace X] [BaireSpace X]

/-- Refine the good locus to one genuine Gδ that is invariant under the
restricted relation. The shrinking and saturation are done in the
original ambient category, not in an auxiliary refined topology. -/
theorem invariant_residual_inside_good_locus (E : Setoid X)
    (base good : Set X) (rBase : base ∈ residual X) (rGood : good ∈ residual X)
    (nonsingular : ∀ S : Set X, S ⊆ base → IsMeagre S → IsMeagre (classSaturate E S)) :
    ∃ U : Set X, U ∈ residual X ∧ IsGδ U ∧ U ⊆ base ∩ good ∧
      ∀ x ∈ U, ∀ y ∈ base, E x y → y ∈ U := by
  let Stage := {V : Set X // V ∈ residual X ∧ IsGδ V}
  obtain ⟨V0,sub0,g0,d0⟩ := mem_residual.mp (inter_mem rBase rGood)
  let start : Stage := ⟨V0,residual_of_dense_Gδ g0 d0,g0⟩
  have extend (W : Stage) : ∃ W' : Stage,
      W'.1 ⊆ W.1 ∩ (classSaturate E (W.1ᶜ ∩ base))ᶜ := by
    have meagreNow : IsMeagre (W.1ᶜ ∩ base) :=
      IsMeagre.inter (by simpa only [IsMeagre,compl_compl] using W.2.1)
    have covered : IsMeagre (classSaturate E (W.1ᶜ ∩ base)) :=
      nonsingular _ inter_subset_right meagreNow
    obtain ⟨V,hV,gV,dV⟩ := mem_residual.mp (inter_mem W.2.1 covered)
    exact ⟨⟨V,residual_of_dense_Gδ gV dV,gV⟩,hV⟩
  choose next spec using extend
  let Run : ℕ → Stage := Nat.rec start (fun _ s => next s)
  let U : Set X := ⋂ n : ℕ, (Run n).1
  have gU : IsGδ U := IsGδ.iInter (fun n => (Run n).2.2)
  have rU : U ∈ residual X := countable_iInter_mem.mpr (fun n => (Run n).2.1)
  refine ⟨U,rU,gU,fun x hx => sub0 (mem_iInter.mp hx 0),?_⟩
  intro x hx y yBase h
  apply mem_iInter.mpr
  intro n
  by_contra bad
  have forbid : x ∈ classSaturate E ((Run n).1ᶜ ∩ base) := ⟨y,⟨bad,yBase⟩,E.symm h⟩
  have nextGood : x ∈ (Run (n+1)).1 := mem_iInter.mp hx (n+1)
  exact (spec (Run n) nextGood).2 forbid

#print axioms invariant_residual_inside_good_locus
end InvariantsUniversality.InvariantChoice.GenericHyperfinite

namespace InvariantsUniversality.InvariantChoice.GenericHyperfinite

open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Classical

private theorem hyperfinite_pullback_through_injective_borel
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {E : Setoid Y}
    {f : X → Y} (mF : Measurable f) (inj : Injective f) (h : DJK.Hyperfinite E) :
    DJK.Hyperfinite (Setoid.comap f E) := by
  obtain ⟨G,monoG,borelG,finG,allG⟩ := h
  let F (n : ℕ) : Setoid X := Setoid.comap f (G n)
  refine ⟨F,fun _ _ e => Setoid.comap_monotone _ (monoG e),?_,?_,?_⟩
  · intro n
    exact (borelG n).preimage ((mF.comp measurable_fst).prodMk (mF.comp measurable_snd))
  · intro n x
    exact Set.Finite.preimage inj.injOn (finG n (f x))
  · exact fun x y => allG (f x) (f y)

private theorem subtype_zero_dimensional {X : Type*} [TopologicalSpace X]
    [ZeroDimensionalSpace X] (S : Set X) : ZeroDimensionalSpace S := by
  apply ZeroDimensionalSpace.of_isTopologicalBasis
    (u := (preimage (Subtype.val : S → X)) '' {U : Set X | IsClopen U})
  · rintro V ⟨U,hU,rfl⟩
    exact hU.preimage continuous_subtype_val
  · exact isTopologicalBasis_subtype isTopologicalBasis_isClopen (fun x => x ∈ S)

private theorem ambient_residual_of_residual_subtype {X : Type*} [TopologicalSpace X]
    {B : Set X} (rB : B ∈ residual X) {S : Set B} (rS : S ∈ residual B) :
    (Subtype.val : B → X) '' S ∈ residual X := by
  have mOff : IsMeagre Bᶜ := by simpa only [IsMeagre,compl_compl] using rB
  have sOff : IsMeagre Sᶜ := by simpa only [IsMeagre,compl_compl] using rS
  have unseen : IsMeagre ((Subtype.val : B → X) '' S)ᶜ := by
    apply (mOff.union sOff.image_val).mono
    intro x hx
    by_cases hxB : x ∈ B
    · exact Or.inr ⟨⟨x,hxB⟩,fun h => hx ⟨⟨x,hxB⟩,h,rfl⟩,rfl⟩
    · exact Or.inl hxB
  simpa only [IsMeagre,compl_compl] using unseen

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
variable [StandardBorelSpace X] [T2Space X] [BaireSpace X]
variable [SecondCountableTopology X] [ZeroDimensionalSpace X]

/-- Generic hyperfiniteness for the actual countable Borel relation on a
zero-dimensional Baire standard Borel space. No supplied hyperfinite
action, generic orbit conjugacy, or determinacy premise occurs. -/
theorem countable_borel_equiv_generically_hyperfinite_direct (E : Setoid X)
    (mE : MeasurableSet {p : X × X | E p.1 p.2})
    (count : ∀ x, {y | E x y}.Countable) :
    ∃ Z : Set X, MeasurableSet Z ∧ Z ∈ residual X ∧
      DJK.Hyperfinite (Setoid.comap (Subtype.val : Z → X) E) := by
  obtain ⟨basis,hBasis⟩ := exists_seq_basis X
  obtain ⟨B,gB,dB,nonsing⟩ :=
    countable_borel_equiv_residual_nonsingular basis hBasis E mE count
  have rB : B ∈ residual X := residual_of_dense_Gδ gB dB
  let _ : StandardBorelSpace B := gB.measurableSet.standardBorel
  let _ : BaireSpace B := gB.baireSpace_of_dense dB
  let EB : Setoid B := Setoid.comap Subtype.val E
  have mEB : MeasurableSet {p : B × B | EB p.1 p.2} :=
    mE.preimage
      ((measurable_subtype_coe.comp measurable_fst).prodMk (measurable_subtype_coe.comp measurable_snd))
  have cEB (x : B) : {y | EB x y}.Countable :=
    (count x.1).preimage Subtype.val_injective
  obtain ⟨θ⟩ := borelInvolutions_of_countable_borel EB mEB cEB
  obtain ⟨bBasis,bBasisTop⟩ := exists_seq_basis B
  obtain ⟨G,gG,dG,mG⟩ := common_residual_continuousOn bBasis bBasisTop θ.act θ.measured
  let good : Set X := (Subtype.val : B → X) '' G
  have rGood : good ∈ residual X := ambient_residual_of_residual_subtype rB
    (residual_of_dense_Gδ gG dG)
  obtain ⟨W,rW,gW,subW,invW⟩ :=
    invariant_residual_inside_good_locus E B good rB rGood nonsing
  have wb (x : W) : x.1 ∈ B := (subW x.2).1
  let inB (x : W) : B := ⟨x.1,wb x⟩
  have inG (x : W) : inB x ∈ G := by
    obtain ⟨u,hu,e⟩ := (subW x.2).2
    exact (show u = inB x from Subtype.ext e) ▸ hu
  let wrap (x : W) : G := ⟨inB x,inG x⟩
  have cB : Continuous inB := continuous_subtype_val.subtype_mk wb
  have cG : Continuous wrap := cB.subtype_mk inG
  have stays (n : ℕ) (x : W) : (θ.act n (inB x)).1 ∈ W :=
    invW x.1 x.2 _ (θ.act n (inB x)).2 (θ.within n (inB x))
  let f (n : ℕ) (x : W) : W := ⟨(θ.act n (inB x)).1,stays n x⟩
  have cF (n : ℕ) : Continuous (f n) :=
    ((continuous_subtype_val.comp (mG n).domRestrict).comp cG).subtype_mk (stays n)
  have invF (n : ℕ) : Involutive (f n) := by
    intro x
    apply Subtype.ext
    have xb : inB (f n x) = θ.act n (inB x) := Subtype.ext rfl
    change (θ.act n (inB (f n x))).1 = x.1
    simp only [xb,θ.twice n (inB x),inB]
  let F (n : ℕ) : W ≃ₜ W :=
    { toFun := f n, invFun := f n, left_inv := invF n, right_inv := invF n,
      continuous_toFun := cF n, continuous_invFun := cF n }
  let EW : Setoid W := Setoid.comap Subtype.val E
  have ow : ∀ n x, EW x (F n x) := fun n x => θ.within n (inB x)
  have fw (x y : W) (h : EW x y) : ∃ n, F n x = y := by
    obtain ⟨n,eq⟩ := θ.covers (inB x) (inB y) h
    exact ⟨n,Subtype.ext (congrArg (fun z : B => z.1) eq)⟩
  let _ : ZeroDimensionalSpace W := subtype_zero_dimensional W
  obtain ⟨wbasis,wbtop⟩ := exists_seq_basis W
  obtain ⟨D,mD,rD,hyper⟩ := residual_hyperfinite_of_homeomorphism_enumeration F ow fw wbasis wbtop
  let Z : Set X := (Subtype.val : W → X) '' D
  have mZ : MeasurableSet Z := (MeasurableEmbedding.subtype_coe gW.measurableSet).measurableSet_image.mpr mD
  have rZ : Z ∈ residual X := ambient_residual_of_residual_subtype rW rD
  have wZ (z : Z) : z.1 ∈ W := by
    obtain ⟨x,_,eq⟩ := z.2
    exact eq ▸ x.2
  let zW (z : Z) : W := ⟨z.1,wZ z⟩
  have dZ (z : Z) : zW z ∈ D := by
    obtain ⟨x,hx,eq⟩ := z.2
    exact (show x = zW z from Subtype.ext eq) ▸ hx
  let lift (z : Z) : D := ⟨zW z,dZ z⟩
  have mlift : Measurable lift := measurable_subtype_coe.subtype_mk.subtype_mk
  have ilift : Injective lift := fun _ _ eq =>
    Subtype.ext (congrArg (fun x : D => x.1.1) eq)
  refine ⟨Z,mZ,rZ,?_⟩
  have pulled := hyperfinite_pullback_through_injective_borel mlift ilift hyper
  exact pulled

#print axioms countable_borel_equiv_generically_hyperfinite_direct
end InvariantsUniversality.InvariantChoice.GenericHyperfinite



namespace InvariantsUniversality.InvariantChoice.RelativeRandomness

open Set Filter MeasureTheory
open scoped ENNReal

variable {I X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- A code is a valid test at precisely those parameters where each of its
literal open levels passes the actual measure budget. -/
def admittedTest (μ : Measure Y) (U : I → ℕ → Set (X × Y))
    (budget : ℕ → ℝ≥0∞) (e : I) (x : X) : Prop :=
  ∀ n, μ (Prod.mk x ⁻¹' U e n) ≤ budget n

theorem admittedTest_borel (μ : Measure Y) [IsFiniteMeasure μ]
    (U : I → ℕ → Set (X × Y)) (mU : ∀ e n, MeasurableSet (U e n))
    (budget : ℕ → ℝ≥0∞) (e : I) :
    MeasurableSet {x | admittedTest μ U budget e x} := by
  rw [show {x | admittedTest μ U budget e x} =
    ⋂ n : ℕ, {x | μ (Prod.mk x ⁻¹' U e n) ≤ budget n} by
      ext x
      simp only [mem_ofPred_eq,mem_iInter,admittedTest]]
  exact MeasurableSet.iInter (fun n =>
    measurableSet_le (measurable_measure_prodMk_left (ν := μ) (mU e n)) measurable_const)

/-- A pair fails relative randomness iff one admitted code catches the
output at every level. The carrier of codes has not been restricted to
codes uniformly valid on all parameters. -/
def caughtByTest (μ : Measure Y) (U : I → ℕ → Set (X × Y))
    (budget : ℕ → ℝ≥0∞) (e : I) : Set (X × Y) :=
  Prod.fst ⁻¹' {x | admittedTest μ U budget e x} ∩ ⋂ n : ℕ, U e n

/-- The good graph is Borel without using determinacy. -/
def avoidsAllTests (μ : Measure Y) (U : I → ℕ → Set (X × Y))
    (budget : ℕ → ℝ≥0∞) : Set (X × Y) :=
  (⋃ e : I, caughtByTest μ U budget e)ᶜ

theorem avoidsAllTests_borel [Countable I] (μ : Measure Y) [IsFiniteMeasure μ]
    (U : I → ℕ → Set (X × Y)) (mU : ∀ e n, MeasurableSet (U e n))
    (budget : ℕ → ℝ≥0∞) :
    MeasurableSet (avoidsAllTests μ U budget) := by
  unfold avoidsAllTests caughtByTest
  exact (MeasurableSet.iUnion (fun e =>
    ((admittedTest_borel μ U mU budget e).preimage measurable_fst).inter
      (MeasurableSet.iInter (mU e)))).compl

omit [MeasurableSpace X] in
/-- For each fixed raw parameter, every valid code contributes a null
forbidden row; invalid codes contribute the empty set. -/
theorem caughtByTest_section_null (μ : Measure Y) (U : I → ℕ → Set (X × Y))
    (budget : ℕ → ℝ≥0∞)
    (arbitrarilySmall : ∀ ε : ℝ≥0∞, 0 < ε → ∃ n, budget n < ε)
    (e : I) (x : X) :
    μ (Prod.mk x ⁻¹' caughtByTest μ U budget e) = 0 := by
  classical
  by_cases admitted : admittedTest μ U budget e x
  · by_contra nz
    obtain ⟨n,hn⟩ := arbitrarilySmall _ (pos_iff_ne_zero.mpr nz)
    have sub : Prod.mk x ⁻¹' caughtByTest μ U budget e ⊆ Prod.mk x ⁻¹' U e n := by
      intro y hy
      have h : (x,y) ∈ ⋂ j : ℕ, U e j := hy.2
      exact mem_iInter.mp h n
    exact (not_lt_of_ge ((measure_mono sub).trans (admitted n))) hn
  · have empty : Prod.mk x ⁻¹' caughtByTest μ U budget e = (∅ : Set Y) := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro y hy
      exact admitted hy.1
    rw [empty,measure_empty]

omit [MeasurableSpace X] in
theorem avoidsAllTests_section_conull [Countable I] (μ : Measure Y)
    (U : I → ℕ → Set (X × Y)) (budget : ℕ → ℝ≥0∞)
    (arbitrarilySmall : ∀ ε : ℝ≥0∞, 0 < ε → ∃ n, budget n < ε)
    (x : X) :
    ∀ᵐ y ∂μ, (x,y) ∈ avoidsAllTests μ U budget := by
  have hz : μ (Prod.mk x ⁻¹' (⋃ e : I, caughtByTest μ U budget e)) = 0 := by
    rw [Set.preimage_iUnion,measure_iUnion_null_iff]
    exact fun e => caughtByTest_section_null μ U budget arbitrarilySmall e x
  exact measure_eq_zero_iff_ae_notMem.mp hz

/-- The original measure-law arm: a single raw output works on a conull
Borel set for a fixed physical input law. -/
theorem constant_on_conull_for_actual_parameter_law [Countable I]
    (μ : Measure Y) [IsProbabilityMeasure μ] (ν : Measure X) [IsProbabilityMeasure ν]
    (U : I → ℕ → Set (X × Y)) (mU : ∀ e n, MeasurableSet (U e n))
    (budget : ℕ → ℝ≥0∞)
    (arbitrarilySmall : ∀ ε : ℝ≥0∞, 0 < ε → ∃ n, budget n < ε) :
    ∃ y : Y, ∀ᵐ x ∂ν, (x,y) ∈ avoidsAllTests μ U budget := by
  have rows : ∀ᵐ x ∂ν, ∀ᵐ y ∂μ, (x,y) ∈ avoidsAllTests μ U budget :=
    Eventually.of_forall (avoidsAllTests_section_conull μ U budget arbitrarilySmall)
  have hG : MeasurableSet {p : X × Y | (p.1,p.2) ∈ avoidsAllTests μ U budget} :=
    avoidsAllTests_borel μ U mU budget
  exact ((Measure.ae_ae_comm hG).mp rows).exists

#print axioms avoidsAllTests_borel
#print axioms avoidsAllTests_section_conull
#print axioms constant_on_conull_for_actual_parameter_law
end InvariantsUniversality.InvariantChoice.RelativeRandomness

section
open Part
def PFun (α β : Type*) :=
  α → Part β

/-- `α →. β` is notation for the type `PFun α β` of partial functions from `α` to `β`. -/
infixr:25 " →. " => PFun


namespace PFun
variable {α β : Type*}
@[coe]
protected def lift (f : α → β) : α →. β := fun a => Part.some (f a)
instance coe : Coe (α → β) (α →. β) := ⟨PFun.lift⟩
end PFun

namespace Nat

section Rfind

variable (p : ℕ →. Bool)

private def lbp (m n : ℕ) : Prop :=
  m = n + 1 ∧ ∀ k ≤ n, false ∈ p k

private theorem wf_lbp (H : ∃ n, true ∈ p n ∧ ∀ k < n, (p k).Dom) : WellFounded (lbp p) :=
  ⟨by
    let ⟨n, pn⟩ := H
    suffices ∀ m k, n ≤ k + m → Acc (lbp p) k by exact fun a => this _ _ (Nat.le_add_left _ _)
    intro m k kn
    induction m generalizing k with (refine ⟨_, fun y r => ?_⟩; rcases r with ⟨rfl, a⟩)
    | zero => injection mem_unique pn.1 (a _ kn)
    | succ m IH => exact IH _ (by rw [Nat.add_right_comm]; exact kn)⟩

variable (H : ∃ n, true ∈ p n ∧ ∀ k < n, (p k).Dom)

/-- Find the smallest `n` satisfying `p n`, where all `p k` for `k < n` are defined as false.
Returns a subtype. -/
def rfindX : { n // true ∈ p n ∧ ∀ m < n, false ∈ p m } :=
  suffices ∀ k, (∀ n < k, false ∈ p n) → { n // true ∈ p n ∧ ∀ m < n, false ∈ p m } from
    this 0 fun _ => (Nat.not_lt_zero _).elim
  @WellFounded.fix _ _ (lbp p) (wf_lbp p H)
    (by
      intro m IH al
      have pm : (p m).Dom := by
        rcases H with ⟨n, h₁, h₂⟩
        rcases lt_trichotomy m n with (h₃ | h₃ | h₃)
        · exact h₂ _ h₃
        · rw [h₃]
          exact h₁.fst
        · injection mem_unique h₁ (al _ h₃)
      cases e : (p m).get pm
      · suffices ∀ᵉ k ≤ m, false ∈ p k from IH _ ⟨rfl, this⟩ fun n h => this _ (le_of_lt_succ h)
        intro n h
        rcases h.lt_or_eq_dec with h | h
        · exact al _ h
        · rw [h]
          exact ⟨_, e⟩
      · exact ⟨m, ⟨_, e⟩, al⟩)

end Rfind

/-- Find the smallest `n` satisfying `p n`, where all `p k` for `k < n` are defined as false.
Returns a `Part`. -/
def rfind (p : ℕ →. Bool) : Part ℕ :=
  ⟨_, fun h => (rfindX p h).1⟩

theorem rfind_spec {p : ℕ →. Bool} {n : ℕ} (h : n ∈ rfind p) : true ∈ p n :=
  h.snd ▸ (rfindX p h.fst).2.1

theorem rfind_min {p : ℕ →. Bool} {n : ℕ} (h : n ∈ rfind p) : ∀ {m : ℕ}, m < n → false ∈ p m :=
  @(h.snd ▸ @((rfindX p h.fst).2.2))

@[simp]
theorem rfind_dom {p : ℕ →. Bool} :
    (rfind p).Dom ↔ ∃ n, true ∈ p n ∧ ∀ {m : ℕ}, m < n → (p m).Dom :=
  Iff.rfl

theorem rfind_dom' {p : ℕ →. Bool} :
    (rfind p).Dom ↔ ∃ n, true ∈ p n ∧ ∀ {m : ℕ}, m ≤ n → (p m).Dom :=
  exists_congr fun _ =>
    and_congr_right fun pn =>
      ⟨fun H _ h => (Decidable.eq_or_lt_of_le h).elim (fun e => e.symm ▸ pn.fst) (H _), fun H _ h =>
        H (le_of_lt h)⟩

@[simp]
theorem mem_rfind {p : ℕ →. Bool} {n : ℕ} :
    n ∈ rfind p ↔ true ∈ p n ∧ ∀ {m : ℕ}, m < n → false ∈ p m :=
  ⟨fun h => ⟨rfind_spec h, @rfind_min _ _ h⟩, fun ⟨h₁, h₂⟩ => by
    let ⟨m, hm⟩ := dom_iff_mem.1 <| (@rfind_dom p).2 ⟨_, h₁, fun {m} mn => (h₂ mn).fst⟩
    rcases lt_trichotomy m n with (h | h | h)
    · injection mem_unique (h₂ h) (rfind_spec hm)
    · rwa [← h]
    · injection mem_unique h₁ (rfind_min hm h)⟩

end Nat

namespace Nat

/--
The type of partial functions recursive in a set of oracles `O` is the smallest type containing
the constant zero, the successor, left and right projections, each oracle `g ∈ O`,
and is closed under pairing, composition, primitive recursion, and μ-recursion.
-/
protected inductive RecursiveIn (O : Set (ℕ →. ℕ)) : (ℕ →. ℕ) → Prop
  | zero : Nat.RecursiveIn O fun _ => 0
  | succ : Nat.RecursiveIn O Nat.succ
  | left : Nat.RecursiveIn O fun n => (Nat.unpair n).1
  | right : Nat.RecursiveIn O fun n => (Nat.unpair n).2
  | oracle : ∀ g ∈ O, Nat.RecursiveIn O g
  | pair {f h : ℕ →. ℕ} (hf : Nat.RecursiveIn O f) (hh : Nat.RecursiveIn O h) :
      Nat.RecursiveIn O fun n => (Nat.pair <$> f n <*> h n)
  | comp {f h : ℕ →. ℕ} (hf : Nat.RecursiveIn O f) (hh : Nat.RecursiveIn O h) :
      Nat.RecursiveIn O fun n => h n >>= f
  | prec {f h : ℕ →. ℕ} (hf : Nat.RecursiveIn O f) (hh : Nat.RecursiveIn O h) :
      Nat.RecursiveIn O fun p =>
        let (a, n) := Nat.unpair p
        n.rec (f a) fun y IH => do
          let i ← IH
          h (Nat.pair a (Nat.pair y i))
  | rfind {f : ℕ →. ℕ} (hf : Nat.RecursiveIn O f) :
      Nat.RecursiveIn O fun a =>
        Nat.rfind fun n => (fun m => m = 0) <$> f (Nat.pair a n)

end Nat

end
namespace InvariantsUniversality.CompactIncompatibility.TreeLower
abbrev Baire := ℕ → ℕ
end InvariantsUniversality.CompactIncompatibility.TreeLower

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open Set Function

/-- Syntax for one fixed numerical oracle, pairing, composition,
primitive recursion, and partial minimization. The clocked evaluator
below is a new explicit arithmetic intermediate language; it is not
identified with the earlier register-machine bank. -/
inductive Expr where
  | zero | succ | left | right | oracle
  | pair : Expr → Expr → Expr
  | comp : Expr → Expr → Expr
  | prim : Expr → Expr → Expr
  | mu : Expr → Expr

def SuccessExtends {A : Type} (u v : Option A) : Prop :=
  ∀ a, u=some a → v=some a

theorem extends_refl {A : Type} (a : Option A) : SuccessExtends a a := fun _ h => h

theorem extends_bind {A B : Type} {u v : Option A} (h : SuccessExtends u v)
    {f g : A → Option B} (h' : ∀ a, SuccessExtends (f a) (g a)) :
    SuccessExtends (u.bind f) (v.bind g) := by
  intro b hb
  cases hu : u with
  | none => rw [hu] at hb; contradiction
  | some a =>
    rw [h a hu]
    rw [hu] at hb
    exact h' a b hb

/-- A known positive result permits continuing. An undefined earlier
test cannot be skipped when certifying a later zero. -/
def boundedSearch (f : ℕ → Option ℕ) : ℕ → ℕ → Option ℕ
  | 0,_ => none
  | N+1,i =>
    match f i with
    | none => none
    | some 0 => some i
    | some (_+1) => boundedSearch f N (i+1)

theorem boundedSearch_extends {f g : ℕ → Option ℕ}
    (h : ∀ i, SuccessExtends (f i) (g i)) {m N : ℕ} (hN : m≤N) (i : ℕ) :
    SuccessExtends (boundedSearch f m i) (boundedSearch g N i) := by
  induction m generalizing N i with
  | zero => intro a ha; contradiction
  | succ m ih =>
    cases N with
    | zero => omega
    | succ N =>
      intro a ha
      cases hf : f i with
      | none => rw [boundedSearch,hf] at ha; contradiction
      | some z =>
        have hg := h i z hf
        cases z with
        | zero => simpa only [boundedSearch,hf,hg] using ha
        | succ z =>
          rw [boundedSearch,hf] at ha
          rw [boundedSearch,hg]
          exact ih (Nat.le_of_succ_le_succ hN) (i+1) a ha

def evalFuel (p : Baire) : ℕ → Expr → ℕ → Option ℕ
  | 0,_,_ => none
  | F+1,c,i =>
    match c with
    | .zero => some 0
    | .succ => some (i+1)
    | .left => some (Nat.unpair i).1
    | .right => some (Nat.unpair i).2
    | .oracle => some (p i)
    | .pair a b => (evalFuel p F a i).bind fun m =>
      (evalFuel p F b i).bind fun n => some (Nat.pair m n)
    | .comp a b => (evalFuel p F b i).bind (evalFuel p F a)
    | .prim a b =>
      let (x,n) := Nat.unpair i
      match n with
      | 0 => evalFuel p F a x
      | n+1 => (evalFuel p F (.prim a b) (Nat.pair x n)).bind fun r =>
        evalFuel p F b (Nat.pair x (Nat.pair n r))
    | .mu a => boundedSearch (fun n => evalFuel p F a (Nat.pair i n)) (F+1) 0

theorem evalFuel_succ_extends (p : Baire) (F : ℕ) :
    ∀ c i, SuccessExtends (evalFuel p F c i) (evalFuel p (F+1) c i) := by
  induction F with
  | zero => intro c i a ha; contradiction
  | succ F ih =>
    intro c i
    cases c with
    | zero | succ | left | right | oracle => exact extends_refl _
    | pair a b =>
      exact extends_bind (ih a i) (fun _ => extends_bind (ih b i) (fun _ => extends_refl _))
    | comp a b =>
      exact extends_bind (ih b i) (ih a)
    | prim a b =>
      simp only [evalFuel]
      rcases Nat.unpair i with ⟨x,n⟩
      cases n with
      | zero => exact ih a x
      | succ n => exact extends_bind (ih (.prim a b) (Nat.pair x n)) (fun r => ih b _)
    | mu a =>
      exact boundedSearch_extends (fun n => ih a (Nat.pair i n)) (Nat.le_succ _) 0

theorem evalFuel_extends (p : Baire) {F G : ℕ} (h : F≤G) (c : Expr) (i : ℕ) :
    SuccessExtends (evalFuel p F c i) (evalFuel p G c i) := by
  induction G,h using Nat.le_induction with
  | base => exact extends_refl _
  | succ G h ih =>
    intro a ha
    exact evalFuel_succ_extends p G c i a (ih a ha)

def Evaluates (p : Baire) (c : Expr) (i a : ℕ) : Prop := ∃ F, evalFuel p F c i=some a

theorem evaluates_unique {p : Baire} {c : Expr} {i a b : ℕ}
    (ha : Evaluates p c i a) (hb : Evaluates p c i b) : a=b := by
  obtain ⟨F,hF⟩ := ha
  obtain ⟨G,hG⟩ := hb
  exact Option.some.inj ((evalFuel_extends p (le_max_left F G) c i a hF).symm.trans
    (evalFuel_extends p (le_max_right F G) c i b hG))

theorem evaluates_comp {p : Baire} {a b : Expr} {i z : ℕ} :
    Evaluates p (.comp a b) i z ↔ ∃ y, Evaluates p b i y ∧ Evaluates p a y z := by
  constructor
  · rintro ⟨(_ | F),h⟩
    · contradiction
    · cases he : evalFuel p F b i with
      | none => rw [evalFuel,he] at h; contradiction
      | some y =>
        rw [evalFuel,he] at h
        exact ⟨y,⟨F,he⟩,⟨F,h⟩⟩
  · rintro ⟨y,⟨F,hF⟩,⟨G,hG⟩⟩
    refine ⟨max F G+1,?_⟩
    rw [evalFuel,evalFuel_extends p (le_max_left F G) b i y hF]
    exact evalFuel_extends p (le_max_right F G) a y z hG

theorem evaluates_prim_zero {p : Baire} {a b : Expr} {x z : ℕ} :
    Evaluates p (.prim a b) (Nat.pair x 0) z ↔ Evaluates p a x z := by
  constructor
  · rintro ⟨(_ | F),h⟩
    · contradiction
    · exact ⟨F,by simpa only [evalFuel,Nat.unpair_pair] using h⟩
  · rintro ⟨F,h⟩
    exact ⟨F+1,by simpa only [evalFuel,Nat.unpair_pair] using h⟩

theorem evaluates_prim_succ {p : Baire} {a b : Expr} {x n z : ℕ} :
    Evaluates p (.prim a b) (Nat.pair x (n+1)) z ↔
      ∃ y, Evaluates p (.prim a b) (Nat.pair x n) y ∧ Evaluates p b (Nat.pair x (Nat.pair n y)) z := by
  constructor
  · rintro ⟨(_ | F),h⟩
    · contradiction
    · simp only [evalFuel,Nat.unpair_pair] at h
      cases he : evalFuel p F (.prim a b) (Nat.pair x n) with
      | none => rw [he] at h; contradiction
      | some y => rw [he] at h; exact ⟨y,⟨F,he⟩,⟨F,h⟩⟩
  · rintro ⟨y,⟨F,hF⟩,⟨G,hG⟩⟩
    refine ⟨max F G+1,?_⟩
    simp only [evalFuel,Nat.unpair_pair]
    rw [evalFuel_extends p (le_max_left F G) (.prim a b) (Nat.pair x n) y hF]
    exact evalFuel_extends p (le_max_right F G) b (Nat.pair x (Nat.pair n y)) z hG

#print axioms evalFuel_extends
#print axioms evaluates_unique
#print axioms evaluates_comp
#print axioms evaluates_prim_succ
end InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
namespace InvariantsUniversality.CompactIncompatibility.TreeLower.ClosedLocalRead
/-- A finite adaptive calculation, accessing the two reals only by
explicit natural addresses. Each positively evaluated node is replayable
on any sufficiently long pair of prefixes. -/
inductive Read (A : Type) where
  | pure : A → Read A
  | input : ℕ → (ℕ → Read A) → Read A
  | witness : ℕ → (ℕ → Read A) → Read A

def Read.eval {A : Type} (x z : Baire) : Read A → A
  | .pure a => a
  | .input i f => (f (x i)).eval x z
  | .witness i f => (f (z i)).eval x z

def Read.bind {A B : Type} (r : Read A) (f : A → Read B) : Read B :=
  match r with
  | .pure a => f a
  | .input i g => .input i (fun j => (g j).bind f)
  | .witness i g => .witness i (fun j => (g j).bind f)

@[simp] theorem Read.eval_bind {A B : Type} (x z : Baire) (r : Read A) (f : A → Read B) :
    (r.bind f).eval x z=(f (r.eval x z)).eval x z := by
  induction r with
  | pure a => rfl
  | input i g ih => exact ih (x i)
  | witness i g ih => exact ih (z i)

end InvariantsUniversality.CompactIncompatibility.TreeLower.ClosedLocalRead

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.OracleRegister
open Set Filter Topology
theorem continuous_discrete_dispatch {Z Y I : Type*}
    [TopologicalSpace Z] [TopologicalSpace Y] [TopologicalSpace I] [DiscreteTopology I]
    {k : Z → I} (hk : Continuous k) {f : I → Z → Y} (hf : ∀ i, Continuous (f i)) :
    Continuous (fun z => f (k z) z) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have hNear : ∀ᶠ w in 𝓝 z, k w = k z :=
    hk.continuousAt ((isOpen_discrete {k z}).mem_nhds (mem_singleton _))
  exact ((hf (k z)).continuousAt.tendsto).congr' (hNear.mono fun w hw => by change f (k z) w = f (k w) w; rw [hw])

end InvariantsUniversality.CompactIncompatibility.TreeLower.OracleRegister

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open Set Function ClosedLocalRead
open scoped Classical
def boundedSearchRead (f : ℕ → Read (Option ℕ)) : ℕ → ℕ → Read (Option ℕ)
  | 0,_ => .pure none
  | N+1,i => (f i).bind fun r =>
    match r with
    | none => .pure none
    | some 0 => .pure (some i)
    | some (_+1) => boundedSearchRead f N (i+1)

theorem boundedSearchRead_exact (f : ℕ → Read (Option ℕ)) (N i : ℕ) (x z : Baire) :
    (boundedSearchRead f N i).eval x z =
      boundedSearch (fun j => (f j).eval x z) N i := by
  induction N generalizing i with
  | zero => rfl
  | succ N ih =>
    rw [boundedSearchRead,Read.eval_bind,boundedSearch]
    rcases (f i).eval x z with (_ | _ | k)
    · rfl
    · rfl
    · exact ih (i+1)

def evalRead (oracle : ℕ → Read ℕ) : ℕ → Expr → ℕ → Read (Option ℕ)
  | 0,_,_ => .pure none
  | F+1,c,i =>
    match c with
    | .zero => .pure (some 0)
    | .succ => .pure (some (i+1))
    | .left => .pure (some (Nat.unpair i).1)
    | .right => .pure (some (Nat.unpair i).2)
    | .oracle => (oracle i).bind (fun n => .pure (some n))
    | .pair a b => (evalRead oracle F a i).bind fun r =>
      match r with
      | none => .pure none
      | some m => (evalRead oracle F b i).bind fun s => .pure (s.map (Nat.pair m))
    | .comp a b => (evalRead oracle F b i).bind fun r =>
      match r with | none => .pure none | some y => evalRead oracle F a y
    | .prim a b =>
      let (x,n) := Nat.unpair i
      match n with
      | 0 => evalRead oracle F a x
      | n+1 => (evalRead oracle F (.prim a b) (Nat.pair x n)).bind fun r =>
        match r with
        | none => .pure none
        | some y => evalRead oracle F b (Nat.pair x (Nat.pair n y))
    | .mu a => boundedSearchRead (fun n => evalRead oracle F a (Nat.pair i n)) (F+1) 0

theorem evalRead_exact (oracle : ℕ → Read ℕ) (x z : Baire) (F : ℕ) :
    ∀ c i, (evalRead oracle F c i).eval x z = evalFuel (fun j => (oracle j).eval x z) F c i := by
  induction F with
  | zero => exact fun _ _ => rfl
  | succ F ih =>
    intro c i
    cases c with
    | zero | succ | left | right => rfl
    | oracle => rw [evalRead,Read.eval_bind]; rfl
    | pair a b =>
      rw [evalRead,evalFuel,Read.eval_bind,ih]
      cases evalFuel (fun j => (oracle j).eval x z) F a i with
      | none => rfl
      | some y =>
        rw [Read.eval_bind,ih]
        cases evalFuel (fun j => (oracle j).eval x z) F b i <;> rfl
    | comp a b =>
      rw [evalRead,evalFuel,Read.eval_bind,ih]
      cases evalFuel (fun j => (oracle j).eval x z) F b i with
      | none => rfl
      | some y => exact ih a y
    | prim a b =>
      simp only [evalRead,evalFuel]
      rcases Nat.unpair i with ⟨a',_ | k⟩
      · exact ih a a'
      · dsimp only
        rw [Read.eval_bind,ih]
        cases evalFuel (fun j => (oracle j).eval x z) F (.prim a b) (Nat.pair a' k) with
        | none => rfl
        | some y => exact ih b _
    | mu a =>
      rw [evalRead,evalFuel,boundedSearchRead_exact]
      simp only [ih]

end InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open Set Function

def codeWord : Expr → List ℕ
  | .zero => [0]
  | .succ => [1]
  | .left => [2]
  | .right => [3]
  | .oracle => [4]
  | .pair a b => 5 :: (codeWord a ++ codeWord b)
  | .comp a b => 6 :: (codeWord a ++ codeWord b)
  | .prim a b => 7 :: (codeWord a ++ codeWord b)
  | .mu a => 8 :: codeWord a

def codeHeight : Expr → ℕ
  | .zero | .succ | .left | .right | .oracle => 1
  | .pair a b | .comp a b | .prim a b => max (codeHeight a) (codeHeight b)+1
  | .mu a => codeHeight a+1

theorem codeHeight_pos (c : Expr) : 0<codeHeight c := by cases c <;> simp [codeHeight]

theorem codeHeight_le_length (c : Expr) : codeHeight c≤(codeWord c).length := by
  induction c <;> simp only [codeHeight,codeWord,List.length_cons,List.length_nil,List.length_append]
  all_goals omega

def parse : ℕ → List ℕ → Option (Expr×List ℕ)
  | 0,_ | _,[] => none
  | N+1,k::xs =>
    let binary (f : Expr→Expr→Expr) :=
      (parse N xs).bind fun (a,ys) =>
        (parse N ys).map fun (b,zs) => (f a b,zs)
    match k with
    | 0 => some (.zero,xs)
    | 1 => some (.succ,xs)
    | 2 => some (.left,xs)
    | 3 => some (.right,xs)
    | 4 => some (.oracle,xs)
    | 5 => binary .pair
    | 6 => binary .comp
    | 7 => binary .prim
    | 8 => (parse N xs).map fun (a,ys) => (.mu a,ys)
    | _ => none

theorem parse_codeWord (c : Expr) (suffix : List ℕ) (N : ℕ) (h : codeHeight c≤N) :
    parse N (codeWord c ++ suffix)=some (c,suffix) := by
  induction c generalizing suffix N with
  | zero | succ | left | right | oracle =>
    cases N with
    | zero => simp [codeHeight] at h
    | succ N => rfl
  | pair a b iha ihb | comp a b iha ihb | prim a b iha ihb =>
    cases N with
    | zero => simp [codeHeight] at h
    | succ N =>
      have hA : codeHeight a≤N := by simp only [codeHeight] at h; omega
      have hB : codeHeight b≤N := by simp only [codeHeight] at h; omega
      simp only [codeWord,List.cons_append,List.append_assoc,parse,
        iha (codeWord b++suffix) N hA]
      change (parse N (codeWord b++suffix)).map _=_
      rw [ihb suffix N hB]
      rfl
  | mu a ih =>
    cases N with
    | zero => simp [codeHeight] at h
    | succ N =>
      have hA : codeHeight a≤N := by simpa only [codeHeight,Nat.succ_le_succ_iff] using h
      simp only [codeWord,List.cons_append,parse,ih suffix N hA]
      rfl

def exprIndex (c : Expr) : ℕ := Encodable.encode (codeWord c)

def exprAt (n : ℕ) : Expr :=
  let w := (Encodable.decode (α:=List ℕ) n).getD []
  match parse w.length w with
  | some (c,[]) => c
  | _ => .zero

@[simp] theorem exprAt_index (c : Expr) : exprAt (exprIndex c)=c := by
  have h := parse_codeWord c [] (codeWord c).length (codeHeight_le_length c)
  rw [List.append_nil] at h
  simp [exprAt,exprIndex,h]

#print axioms parse_codeWord
#print axioms exprAt_index
end InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open Set Function MeasureTheory ClosedLocalRead
open scoped Classical

theorem readEval_continuous {A : Type} [TopologicalSpace A] (r : Read A) (z : Baire) :
    Continuous (fun p : Baire => r.eval p z) := by
  induction r with
  | pure a => exact continuous_const
  | input j f ih =>
    have hk : Continuous (fun p : Baire => p j) := continuous_apply j
    exact OracleRegister.continuous_discrete_dispatch hk (f:=fun i p => (f i).eval p z) ih
  | witness j f ih => exact ih (z j)

local instance : TopologicalSpace (Option ℕ) := ⊥
local instance : DiscreteTopology (Option ℕ) := ⟨rfl⟩

theorem evalFuel_continuous (F : ℕ) (c : Expr) (i : ℕ) :
    Continuous (fun p : Baire => evalFuel p F c i) := by
  let r (j : ℕ) : Read ℕ := .input j Read.pure
  have h := readEval_continuous (evalRead r F c i) (fun _ => 0)
  convert h using 1
  funext x
  rw [evalRead_exact]
  rfl

theorem evaluates_borel (c : Expr) (i a : ℕ) : MeasurableSet {p : Baire | Evaluates p c i a} := by
  rw [show {p : Baire | Evaluates p c i a} =
    ⋃ F : ℕ, (fun p : Baire => evalFuel p F c i) ⁻¹' {some a} by ext p; simp [Evaluates]]
  exact MeasurableSet.iUnion fun F => ((isClosed_singleton (x:=some a)).preimage
    (evalFuel_continuous F c i)).measurableSet

def ExprTotal (c : Expr) (p : Baire) : Prop := ∀ i, ∃ a, Evaluates p c i a

theorem exprTotal_borel (c : Expr) : MeasurableSet {p | ExprTotal c p} := by
  rw [show {p | ExprTotal c p} =
    ⋂ i : ℕ, ⋃ a : ℕ, {p | Evaluates p c i a} by ext p; simp [ExprTotal]]
  exact MeasurableSet.iInter fun i => MeasurableSet.iUnion fun a => evaluates_borel c i a

noncomputable def exprOutput (c : Expr) (p : Baire) (i : ℕ) : ℕ :=
  if h : ∃ a, Evaluates p c i a then Classical.choose h else 0

theorem exprOutput_of_evaluates {c : Expr} {p : Baire} {i a : ℕ}
    (h : Evaluates p c i a) : exprOutput c p i=a := by
  have he : ∃ b, Evaluates p c i b := ⟨a,h⟩
  rw [exprOutput,dite_eq_left he]
  exact evaluates_unique (Classical.choose_spec he) h

theorem exprOutput_spec (c : Expr) (p : Baire) (i a : ℕ) :
    exprOutput c p i=a ↔ Evaluates p c i a ∨ (¬ ∃ b, Evaluates p c i b) ∧ a=0 := by
  by_cases h : ∃ b, Evaluates p c i b
  · obtain ⟨b,hb⟩ := h
    rw [exprOutput_of_evaluates hb]
    constructor
    · rintro rfl
      exact Or.inl hb
    · rintro (ha | ⟨hn,_⟩)
      · exact evaluates_unique hb ha
      · exact False.elim (hn ⟨b,hb⟩)
  · rw [exprOutput,dite_eq_right h]
    constructor
    · exact fun hg => Or.inr ⟨h,hg.symm⟩
    · rintro (ha | ⟨_,hh⟩)
      · exact False.elim (h ⟨a,ha⟩)
      · exact hh.symm

theorem exprOutput_borel (c : Expr) (i : ℕ) : Measurable (fun p => exprOutput c p i) := by
  apply measurable_to_countable'
  intro a
  change MeasurableSet {p | exprOutput c p i=a}
  rw [show {p | exprOutput c p i=a} =
    {p | Evaluates p c i a} ∪ ((⋃ b : ℕ, {p | Evaluates p c i b})ᶜ ∩ { _p : Baire | a=0}) by
      ext p; simp only [mem_ofPred_eq,mem_union,mem_inter_iff,mem_compl_iff,mem_iUnion]; exact exprOutput_spec c p i a]
  exact (evaluates_borel c i a).union
    ((MeasurableSet.iUnion fun b => evaluates_borel c i b).compl.inter (MeasurableSet.const _))

/-- A concrete Borel bank with literal numerical expression indices.
Malformed or non-total expressions use only the nominated fallback. -/
noncomputable def expressionBank (fallback : Baire) (n : ℕ) (p : Baire) : Baire :=
  if ExprTotal (exprAt n) p then exprOutput (exprAt n) p else fallback

theorem expressionBank_borel (fallback : Baire) (n : ℕ) : Measurable (expressionBank fallback n) :=
  Measurable.ite (exprTotal_borel _) (measurable_pi_iff.mpr (exprOutput_borel _)) measurable_const

theorem expressionBank_exact (fallback : Baire) (p : Baire) (c : Expr) (g : Baire)
    (h : ∀ i, Evaluates p c i (g i)) : expressionBank fallback (exprIndex c) p=g := by
  have ht : ExprTotal c p := fun i => ⟨g i,h i⟩
  rw [expressionBank,exprAt_index,ite_eq_left ht]
  exact funext fun i => exprOutput_of_evaluates (h i)

#print axioms expressionBank_borel
#print axioms expressionBank_exact
end InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open Set Function
open scoped Classical

theorem boundedSearch_exact (f : ℕ → Option ℕ) (N i a : ℕ) :
    boundedSearch f N i=some a ↔ i ≤ a ∧ a < i + N ∧ f a=some 0 ∧
      ∀ j, i≤j → j<a → ∃ n, 0<n ∧ f j=some n := by
  induction N generalizing i with
  | zero => simp [boundedSearch]; omega
  | succ N ih =>
    cases he : f i with
    | none =>
      rw [boundedSearch,he]
      constructor
      · intro h; contradiction
      · rintro ⟨hia,_,h0,hPrev⟩
        rcases eq_or_lt_of_le hia with h | h
        · subst a; rw [he] at h0; contradiction
        · obtain ⟨n,_,hn⟩ := hPrev i le_rfl h
          rw [he] at hn
          contradiction
    | some b =>
      cases b with
      | zero =>
        rw [boundedSearch,he]
        constructor
        · intro h
          have h' : i=a := Option.some.inj h
          subst a
          exact ⟨le_rfl,by omega,he,fun j h₁ h₂ => False.elim (h₂.not_ge h₁)⟩
        · rintro ⟨hia,_,_,hPrev⟩
          rcases eq_or_lt_of_le hia with h | h
          · rw [h]
          · obtain ⟨k,hk,hh⟩ := hPrev i le_rfl h
            exact False.elim (by rw [he] at hh; have := Option.some.inj hh; omega)
      | succ b =>
        rw [boundedSearch,he,ih]
        constructor
        · rintro ⟨h₁,h₂,hz,hp⟩
          refine ⟨by omega,by omega,hz,fun j hj hja => ?_⟩
          by_cases hh : j=i
          · subst j; exact ⟨b+1,by omega,he⟩
          · exact hp j (by omega) hja
        · rintro ⟨h₁,h₂,hz,hp⟩
          have hn : i≠a := by
            intro hh
            subst a
            rw [he] at hz
            have h := Option.some.inj hz
            omega
          exact ⟨by omega,by omega,hz,fun j hj hj' => hp j (by omega) hj'⟩

theorem evaluates_mu {p : Baire} {c : Expr} {i a : ℕ} :
    Evaluates p (.mu c) i a ↔ Evaluates p c (Nat.pair i a) 0 ∧
      ∀ j<a, ∃ n, 0<n ∧ Evaluates p c (Nat.pair i j) n := by
  constructor
  · rintro ⟨(_ | F),h⟩
    · contradiction
    · obtain ⟨_,_,h0,hp⟩ := (boundedSearch_exact _ _ _ _).mp h
      refine ⟨⟨F,h0⟩,fun j hj => ?_⟩
      obtain ⟨n,hn,he⟩ := hp j (Nat.zero_le _) hj
      exact ⟨n,hn,F,he⟩
  · rintro ⟨⟨F,hF⟩,h⟩
    choose val pos fuel spec using fun j : Fin a => h j.val j.isLt
    let N := max (max a F) ((Finset.univ : Finset (Fin a)).sup fuel)
    refine ⟨N+1,(boundedSearch_exact _ _ _ _).mpr ⟨Nat.zero_le _,?_,?_,?_⟩⟩
    · have hh : a≤N := (le_max_left _ _).trans (le_max_left _ _)
      omega
    · exact evalFuel_extends p ((le_max_right a F).trans (le_max_left _ _)) c _ _ hF
    · intro j _ hj
      let t : Fin a := ⟨j,hj⟩
      have ht : fuel t≤N := (Finset.le_sup (f:=fuel) (Finset.mem_univ t)).trans (le_max_right _ _)
      exact ⟨val t,pos t,evalFuel_extends p ht c _ _ (spec t)⟩


end InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic


namespace InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open Set Function

def oracleSet (p : Baire) : Set (ℕ →. ℕ) := {fun i => Part.some (p i)}

def denote (p : Baire) : Expr → ℕ →. ℕ
  | .zero => fun _ => Part.some 0
  | .succ => fun i => Part.some (i+1)
  | .left => fun i => Part.some (Nat.unpair i).1
  | .right => fun i => Part.some (Nat.unpair i).2
  | .oracle => fun i => Part.some (p i)
  | .pair f g => fun i => Nat.pair <$> denote p f i <*> denote p g i
  | .comp f g => fun i => denote p g i >>= denote p f
  | .prim f g => fun i =>
    let (x,n) := Nat.unpair i
    n.rec (denote p f x) fun j prev => prev >>= fun r => denote p g (Nat.pair x (Nat.pair j r))
  | .mu f => fun i => Nat.rfind fun n => (fun m => decide (m=0)) <$> denote p f (Nat.pair i n)

theorem denote_recursiveIn (p : Baire) (c : Expr) : Nat.RecursiveIn (oracleSet p) (denote p c) := by
  induction c with
  | zero => exact .zero
  | succ => exact .succ
  | left => exact .left
  | right => exact .right
  | oracle => exact .oracle _ (mem_singleton _)
  | pair _ _ hf hg => exact .pair hf hg
  | comp _ _ hf hg => exact .comp hf hg
  | prim _ _ hf hg => exact .prec hf hg
  | mu _ hf => exact .rfind hf

theorem recursiveIn_denoted (p : Baire) {f : ℕ →. ℕ} (h : Nat.RecursiveIn (oracleSet p) f) :
    ∃ c : Expr, denote p c=f := by
  induction h with
  | zero => exact ⟨.zero,rfl⟩
  | succ => exact ⟨.succ,rfl⟩
  | left => exact ⟨.left,rfl⟩
  | right => exact ⟨.right,rfl⟩
  | oracle g hg =>
    have hG : g=(fun i => Part.some (p i)) := hg
    exact ⟨.oracle,hG.symm⟩
  | pair _ _ hA hB =>
    obtain ⟨a,rfl⟩ := hA
    obtain ⟨b,rfl⟩ := hB
    exact ⟨.pair a b,rfl⟩
  | comp _ _ hA hB =>
    obtain ⟨a,rfl⟩ := hA
    obtain ⟨b,rfl⟩ := hB
    exact ⟨.comp a b,rfl⟩
  | prec _ _ hA hB =>
    obtain ⟨a,rfl⟩ := hA
    obtain ⟨b,rfl⟩ := hB
    exact ⟨.prim a b,rfl⟩
  | rfind _ hA =>
    obtain ⟨a,rfl⟩ := hA
    exact ⟨.mu a,rfl⟩

theorem evaluates_pair_iff {p : Baire} {f g : Expr} {i a : ℕ} :
    Evaluates p (.pair f g) i a ↔ ∃ u v, Evaluates p f i u ∧ Evaluates p g i v ∧ Nat.pair u v=a := by
  constructor
  · rintro ⟨(_ | F),h⟩
    · contradiction
    · rw [evalFuel] at h
      cases hu : evalFuel p F f i with
      | none => rw [hu] at h; contradiction
      | some u =>
        rw [hu] at h
        cases hv : evalFuel p F g i with
        | none => rw [Option.bind, hv] at h; contradiction
        | some v =>
          change (evalFuel p F g i).bind (fun n => some (Nat.pair u n))=some a at h
          rw [hv] at h
          exact ⟨u,v,⟨F,hu⟩,⟨F,hv⟩,Option.some.inj h⟩
  · rintro ⟨u,v,⟨F,hF⟩,⟨G,hG⟩,rfl⟩
    refine ⟨max F G+1,?_⟩
    rw [evalFuel,evalFuel_extends p (le_max_left F G) f i u hF]
    change (evalFuel p (max F G) g i).bind (fun y => some (Nat.pair u y))=_
    rw [evalFuel_extends p (le_max_right F G) g i v hG]
    rfl

theorem evaluates_denote (p : Baire) (c : Expr) :
    ∀ i a, Evaluates p c i a ↔ a∈denote p c i := by
  induction c with
  | zero | succ | left | right | oracle =>
    intro i a
    simp only [Evaluates,denote,Part.mem_some_iff]
    constructor
    · rintro ⟨(_ | F),h⟩
      · contradiction
      · exact (Option.some.inj h).symm
    · intro h
      exact ⟨1,congrArg some h.symm⟩
  | pair f g hf hg =>
    intro i a
    rw [evaluates_pair_iff]
    change (∃ u v, Evaluates p f i u ∧ Evaluates p g i v ∧ Nat.pair u v=a) ↔
      a ∈ (Part.map Nat.pair (denote p f i)).bind (fun f' => Part.map f' (denote p g i))
    simp only [Part.mem_bind_iff,Part.mem_map_iff,hf,hg]
    constructor
    · rintro ⟨u,v,hu,hv,rfl⟩
      exact ⟨Nat.pair u,⟨u,hu,rfl⟩,v,hv,rfl⟩
    · rintro ⟨_,⟨u,hu,rfl⟩,v,hv,he⟩
      exact ⟨u,v,hu,hv,he⟩
  | comp f g hf hg =>
    intro i a
    rw [evaluates_comp]
    change (∃ y, Evaluates p g i y ∧ Evaluates p f y a) ↔ a ∈ (denote p g i).bind (denote p f)
    exact (exists_congr fun y => and_congr (hg i y) (hf y a)).trans
      (Part.mem_bind_iff (f:=denote p g i) (g:=denote p f) (b:=a)).symm
  | prim f g hf hg =>
    intro i
    have hAux (x n a : ℕ) : Evaluates p (.prim f g) (Nat.pair x n) a ↔
        a ∈ denote p (.prim f g) (Nat.pair x n) := by
      induction n generalizing a with
      | zero =>
        rw [evaluates_prim_zero]
        have hD : denote p (.prim f g) (Nat.pair x 0)=denote p f x := by
          simp only [denote,Nat.unpair_pair]
          rfl
        rw [hD]
        exact hf x a
      | succ n ih =>
        rw [evaluates_prim_succ]
        have hD : denote p (.prim f g) (Nat.pair x (n+1)) =
          (denote p (.prim f g) (Nat.pair x n)).bind (fun y =>
            denote p g (Nat.pair x (Nat.pair n y))) := by simp only [denote,Nat.unpair_pair]; rfl
        rw [hD,Part.mem_bind_iff]
        exact exists_congr fun y => and_congr (ih y) (hg _ a)
    simpa only [Nat.pair_unpair] using hAux (Nat.unpair i).1 (Nat.unpair i).2
  | mu f hf =>
    intro i a
    rw [evaluates_mu]
    change (Evaluates p f (Nat.pair i a) 0 ∧
      ∀ j<a, ∃ n, 0<n ∧ Evaluates p f (Nat.pair i j) n) ↔
      a ∈ Nat.rfind (fun n => Part.map (fun m => decide (m=0)) (denote p f (Nat.pair i n)))
    constructor
    · rintro ⟨hz,hh⟩
      refine Nat.mem_rfind.mpr ⟨(Part.mem_map_iff _).mpr ⟨0,(hf _ _).mp hz,rfl⟩,fun {j} hj => ?_⟩
      obtain ⟨n,hn,h⟩ := hh j hj
      exact (Part.mem_map_iff _).mpr ⟨n,(hf _ _).mp h,decide_eq_false (Nat.ne_of_gt hn)⟩
    · intro h
      obtain ⟨h0,hPrev⟩ := Nat.mem_rfind.mp h
      obtain ⟨n,hn,hnEq⟩ := (Part.mem_map_iff _).mp h0
      have h0' : n=0 := of_decide_eq_true hnEq
      refine ⟨(hf _ _).mpr (h0' ▸ hn),fun j hj => ?_⟩
      obtain ⟨d,hd,hdNe⟩ := (Part.mem_map_iff _).mp (hPrev hj)
      have hNe : d≠0 := fun he => by subst d; contradiction
      exact ⟨d,Nat.pos_of_ne_zero hNe,(hf _ _).mpr hd⟩

/-- Exact agreement with the pinned oracle-computability calculus,
including partiality and unbounded minimization. The only permitted
oracle is the specified real p. -/
theorem recursiveIn_compile_exact (p : Baire) {f : ℕ →. ℕ} :
    Nat.RecursiveIn (oracleSet p) f ↔ ∃ c : Expr, ∀ i a, Evaluates p c i a ↔ a∈f i := by
  constructor
  · intro h
    obtain ⟨c,rfl⟩ := recursiveIn_denoted p h
    exact ⟨c,evaluates_denote p c⟩
  · rintro ⟨c,h⟩
    have heq : denote p c=f := funext fun i => Part.ext fun a => ((evaluates_denote p c i a).symm.trans (h i a))
    exact heq ▸ denote_recursiveIn p c

#print axioms recursiveIn_compile_exact
end InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic


namespace InvariantsUniversality.InvariantChoice.FiniteSlices
open Set Part
open InvariantsUniversality.JPCube (Cantor)
abbrev ActualTotalRecursiveIn (O : Set (ℕ→.ℕ)) (f : ℕ→ℕ) : Prop :=
  Nat.RecursiveIn O (fun n=>Part.some (f n))
def physicalTapeOracle (x : Cantor) : ℕ→.ℕ := fun i=>Part.some (x i).toNat
def physicalTapeReducesTo (x y : Cantor) : Prop :=
  Nat.RecursiveIn ({physicalTapeOracle y} : Set (ℕ→.ℕ)) (physicalTapeOracle x)

private theorem physicalRecursiveIn_subst {O Q : Set (ℕ→.ℕ)} {f : ℕ→.ℕ}
    (h : Nat.RecursiveIn O f) (hq : ∀ g∈O,Nat.RecursiveIn Q g) :
    Nat.RecursiveIn Q f := by
  induction h with
  | zero => exact .zero
  | succ => exact .succ
  | left => exact .left
  | right => exact .right
  | oracle g hg => exact hq g hg
  | pair _ _ ihf ihg => exact .pair ihf ihg
  | comp _ _ ihf ihg => exact .comp ihf ihg
  | prec _ _ ihf ihg => exact .prec ihf ihg
  | rfind _ ih => exact .rfind ih

theorem physicalTapeReducesTo_trans {x y z : Cantor}
    (hx : physicalTapeReducesTo x y) (hy : physicalTapeReducesTo y z) :
    physicalTapeReducesTo x z := by
  apply physicalRecursiveIn_subst hx
  intro g hg
  have he : g=physicalTapeOracle y := hg
  exact he.symm ▸ hy

end InvariantsUniversality.InvariantChoice.FiniteSlices

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

open Set MeasureTheory
open InvariantsUniversality.JPCube (Cantor)

def MatchesTape (code : Expr) (parent child : Cantor) : Prop :=
  ∀ n, Evaluates (fun i=>(parent i).toNat) code n (child n).toNat

theorem matchesTape_measurable {A : Type*} [MeasurableSpace A]
    (p q : A→Cantor) (hp : Measurable p) (hq : Measurable q) (code : Expr) :
    MeasurableSet {x | MatchesTape code (p x) (q x)} := by
  have hbase : Measurable (fun x i=>(p x i).toNat) :=
    measurable_pi_iff.mpr fun n=>
      (measurable_of_countable Bool.toNat).comp ((measurable_pi_apply n).comp hp)
  have hbit (n : ℕ) (a : Bool) : MeasurableSet {x | q x n=a} :=
    ((measurable_pi_apply n).comp hq) (measurableSet_singleton a)
  have h : {x | MatchesTape code (p x) (q x)} =
      ⋂ n : ℕ, ⋃ a : Bool, ({x | q x n=a} ∩
      {x | Evaluates (fun i=>(p x i).toNat) code n a.toNat}) := by
    ext x
    simp only [MatchesTape,mem_ofPred_eq,mem_iInter,mem_iUnion,mem_inter_iff]
    exact ⟨fun h n=>⟨q x n,rfl,h n⟩,fun h n=>by
      obtain ⟨a,ha,he⟩:=h n
      exact ha.symm ▸ he⟩
  rw [h]
  exact MeasurableSet.iInter fun n=>MeasurableSet.iUnion fun a=>
    (hbit n a).inter (hbase (evaluates_borel code n a.toNat))


end InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

open Set Filter MeasureTheory
open scoped ENNReal
open InvariantsUniversality.JPCube (Cantor fairHaar)

/-- Relative programmability of the actual output tape, including exact
termination at every queried bit. This Borel form avoids a quantified
choice of handlers when passing to independent coordinates. -/
def CompilesTape (target oracle : Cantor) : Prop :=
  ∃ c : Expr, MatchesTape c oracle target

theorem compilesTape_measurable {A : Type*} [MeasurableSpace A]
    (p q : A→Cantor) (hp : Measurable p) (hq : Measurable q) :
    MeasurableSet {x | CompilesTape (p x) (q x)} := by
  rw [show {x | CompilesTape (p x) (q x)}=
      ⋃ n, {x | MatchesTape (exprAt n) (q x) (p x)} by
    ext x
    constructor
    · rintro ⟨c,h⟩
      exact mem_iUnion.mpr ⟨exprIndex c,by simpa only [mem_ofPred_eq,exprAt_index] using h⟩
    · intro h
      obtain ⟨n,hn⟩:=mem_iUnion.mp h
      exact ⟨exprAt n,hn⟩]
  exact MeasurableSet.iUnion fun n=>matchesTape_measurable q p hq hp _


end InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open Set Part
open InvariantsUniversality.JPCube (Cantor)
open InvariantsUniversality.CompactIncompatibility.TreeLower (Baire)
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

theorem compilesTape_iff_actual_recursiveIn (target oracle : Cantor) :
    CompilesTape target oracle ↔ ActualTotalRecursiveIn (oracleSet (fun i=>(oracle i).toNat))
      (fun i=>(target i).toNat) := by
  let p : Baire := fun i=>(oracle i).toNat
  let f : ℕ→.ℕ := fun i=>Part.some ((target i).toNat)
  have hf := recursiveIn_compile_exact p (f:=f)
  constructor
  · rintro ⟨c,hc⟩
    refine hf.mpr ⟨c,fun i a=>⟨?_,?_⟩⟩
    · intro ha
      have e : a=(target i).toNat := evaluates_unique ha (hc i)
      change a∈Part.some ((target i).toNat)
      exact Part.mem_some_iff.mpr e
    · intro ha
      change a∈Part.some ((target i).toNat) at ha
      rw [Part.mem_some_iff.mp ha]
      exact hc i
  · intro h
    obtain ⟨c,hc⟩:=hf.mp h
    exact ⟨c,fun i=>(hc i (target i).toNat).mpr (Part.mem_some _)⟩

end InvariantsUniversality.InvariantChoice.FiniteSlices


namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open Set Filter MeasureTheory
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

def actualTapeDegreeSame (x y : Cantor) : Prop :=
  physicalTapeReducesTo x y ∧ physicalTapeReducesTo y x

theorem actualTapeDegreeSame_equivalence : Equivalence actualTapeDegreeSame where
  refl _ := ⟨Nat.RecursiveIn.oracle _ rfl,Nat.RecursiveIn.oracle _ rfl⟩
  symm h := ⟨h.2,h.1⟩
  trans h g := ⟨physicalTapeReducesTo_trans h.1 g.1,physicalTapeReducesTo_trans g.2 h.2⟩

theorem actualTapeDegreeSame_borel :
    MeasurableSet {p : Cantor×Cantor | actualTapeDegreeSame p.1 p.2} := by
  rw [show {p : Cantor×Cantor | actualTapeDegreeSame p.1 p.2} =
      {p | CompilesTape p.1 p.2} ∩ {p | CompilesTape p.2 p.1} by
    ext p
    change (physicalTapeReducesTo p.1 p.2 ∧ physicalTapeReducesTo p.2 p.1) ↔
      (CompilesTape p.1 p.2 ∧ CompilesTape p.2 p.1)
    exact and_congr (compilesTape_iff_actual_recursiveIn _ _).symm
      (compilesTape_iff_actual_recursiveIn _ _).symm]
  exact (compilesTape_measurable _ _ measurable_fst measurable_snd).inter
    (compilesTape_measurable _ _ measurable_snd measurable_fst)

theorem actualTapeReducesTo_countable (p : Cantor) : {q | physicalTapeReducesTo q p}.Countable := by
  let P := fun n=>(p n).toNat
  let bank := fun n i=>decide (expressionBank (fun _=>0) n P i=1)
  apply (Set.countable_range bank).mono
  intro q h
  obtain ⟨c,hc⟩:=(compilesTape_iff_actual_recursiveIn _ _).mpr h
  have he := expressionBank_exact (fun _=>0) P c (fun n=>(q n).toNat) hc
  exact ⟨exprIndex c,by
    funext i
    change decide (expressionBank (fun _=>0) (exprIndex c) P i=1)=q i
    rw [he]
    cases hqi : q i <;> simp [hqi]⟩

theorem actualTapeDegreeSame_countable (p : Cantor) : {q | actualTapeDegreeSame p q}.Countable :=
  (actualTapeReducesTo_countable p).mono (fun _ h=>h.2)


end InvariantsUniversality.InvariantChoice.FiniteSlices

namespace InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
def tapeNat (x : Tape) : ℕ→ℕ := fun n=>(x n).toNat

abbrev TotalRecursiveIn (O : Set (ℕ→.ℕ)) (f : ℕ→ℕ) :=
  Nat.RecursiveIn O (fun n=>Part.some (f n))

abbrev tapeOracle (x : Tape) : Set (ℕ→.ℕ) := {fun n=>Part.some (tapeNat x n)}

end InvariantsUniversality.Chapter8.DegreeObstructions

namespace InvariantsUniversality.InvariantChoice.RelativeRandomness

open Set Function Filter MeasureTheory Part
open scoped ENNReal Topology
open InvariantsUniversality.Chapter8.RawRepresentations
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.ClassHitTests (rawCylinder_open)
open InvariantsUniversality.Chapter8.DegreeObstructions (tapeNat tapeOracle)
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open InvariantsUniversality.JPCube (fairHaar)

theorem tapeNat_continuous : Continuous tapeNat := by
  apply continuous_pi
  intro n
  exact (continuous_of_discreteTopology : Continuous Bool.toNat).comp (continuous_apply n)

/-- The original finite-word cylinders produced by a partial oracle
enumeration. An invalid output number contributes no cylinder. -/
def oracleEnumeratedLevel (f : ℕ →. ℕ) (n : ℕ) : Set Tape :=
  {y | ∃ i : ℕ, ∃ w : Word, Encodable.encode w ∈ f (Nat.pair n i) ∧ y ∈ rawCylinder w}

/-- The level code is literal, using the same relative evaluator already
proved sound and complete for `Nat.RecursiveIn` on the original raw oracle. -/
def actualTestLevel (e n : ℕ) : Set (Tape × Tape) :=
  {z | ∃ i : ℕ, ∃ w : Word,
    Evaluates (tapeNat z.1) (exprAt e) (Nat.pair n i) (Encodable.encode w) ∧
      z.2 ∈ rawCylinder w}

theorem actualTestLevel_borel (e n : ℕ) : MeasurableSet (actualTestLevel e n) := by
  rw [show actualTestLevel e n = ⋃ i : ℕ, ⋃ w : Word,
    (tapeNat ⁻¹' {p | Evaluates p (exprAt e) (Nat.pair n i) (Encodable.encode w)}) ×ˢ rawCylinder w by
      ext z
      simp only [actualTestLevel,mem_ofPred_eq,mem_iUnion,mem_prod,mem_preimage]]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun w =>
    (((evaluates_borel (exprAt e) (Nat.pair n i) (Encodable.encode w)).preimage
      tapeNat_continuous.measurable).prod (rawCylinder_open w).measurableSet)

theorem oracleEnumeratedLevel_open (f : ℕ →. ℕ) (n : ℕ) :
    IsOpen (oracleEnumeratedLevel f n) := by
  classical
  rw [show oracleEnumeratedLevel f n = ⋃ i : ℕ, ⋃ w : Word,
      if Encodable.encode w ∈ f (Nat.pair n i) then rawCylinder w else ∅ by
    ext y
    simp only [oracleEnumeratedLevel,mem_ofPred_eq,mem_iUnion]
    apply exists_congr
    intro i
    apply exists_congr
    intro w
    by_cases h : Encodable.encode w ∈ f (Nat.pair n i) <;> simp [h]]
  exact isOpen_iUnion fun i => isOpen_iUnion fun w => by
    by_cases h : Encodable.encode w ∈ f (Nat.pair n i)
    · simpa only [ite_eq_left h] using rawCylinder_open w
    · simpa only [ite_eq_right h] using (isOpen_empty : IsOpen (∅ : Set Tape))

theorem actualTestLevel_section_exact (x : Tape) (e n : ℕ) :
    Prod.mk x ⁻¹' actualTestLevel e n =
      oracleEnumeratedLevel (denote (tapeNat x) (exprAt e)) n := by
  ext y
  change (∃ i : ℕ, ∃ w : Word, Evaluates (tapeNat x) (exprAt e)
    (Nat.pair n i) (Encodable.encode w) ∧ y ∈ rawCylinder w) ↔ _
  simp only [oracleEnumeratedLevel,mem_ofPred_eq,evaluates_denote]

/-- A test level n is allowed the original fair budget 2^(-n-1);
numbering levels from zero is the only index shift. -/
noncomputable def fairTestBudget (n : ℕ) : ℝ≥0∞ := ((2 : ℝ≥0∞)⁻¹) ^ (n+1)

private theorem fairTestBudget_small (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ n : ℕ, fairTestBudget n < ε := by
  have hbase : ((2 : ℝ≥0∞)⁻¹) < 1 := ENNReal.inv_lt_one.mpr (by norm_num)
  have hlim := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hbase
  obtain ⟨n,hn⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  have hcoord : fairTestBudget n ≤ ((2 : ℝ≥0∞)⁻¹) ^ n := by
    rw [fairTestBudget,pow_succ]
    exact (mul_le_mul_right hbase.le _).trans_eq (mul_one _)
  exact ⟨n,hcoord.trans_lt hn⟩

/-- Literal relative Martin-Löf randomness, using every actual uniform
oracle-c.e. family of finite-word cylinders with its actual level bounds. -/
def MartinLofRelative (x y : Tape) : Prop :=
  ∀ f : ℕ →. ℕ, Nat.RecursiveIn (tapeOracle x) f →
    (∀ n, fairHaar (oracleEnumeratedLevel f n) ≤ fairTestBudget n) →
    ∃ n, y ∉ oracleEnumeratedLevel f n

theorem martinLofRelative_bank_exact (x y : Tape) :
    MartinLofRelative x y ↔
      (x,y) ∈ avoidsAllTests fairHaar actualTestLevel fairTestBudget := by
  classical
  change MartinLofRelative x y ↔ (x,y) ∉ ⋃ e : ℕ, caughtByTest fairHaar actualTestLevel fairTestBudget e
  constructor
  · intro rand h
    obtain ⟨e,he⟩ := mem_iUnion.mp h
    let f := denote (tapeNat x) (exprAt e)
    have recF : Nat.RecursiveIn (tapeOracle x) f :=
      denote_recursiveIn (tapeNat x) (exprAt e)
    have adm : admittedTest fairHaar actualTestLevel fairTestBudget e x := he.1
    have mass (n : ℕ) : fairHaar (oracleEnumeratedLevel f n) ≤ fairTestBudget n := by
      change fairHaar (oracleEnumeratedLevel (denote (tapeNat x) (exprAt e)) n) ≤ _
      rw [← actualTestLevel_section_exact]
      exact adm n
    obtain ⟨n,hn⟩ := rand f recF mass
    have inside : (x,y) ∈ actualTestLevel e n := mem_iInter.mp he.2 n
    apply hn
    change y ∈ oracleEnumeratedLevel (denote (tapeNat x) (exprAt e)) n
    rw [← actualTestLevel_section_exact]
    exact inside
  · intro good f recF mass
    obtain ⟨e,he⟩ := recursiveIn_denoted (tapeNat x) recF
    let code := exprIndex e
    have eq (n : ℕ) : Prod.mk x ⁻¹' actualTestLevel code n = oracleEnumeratedLevel f n := by
      rw [actualTestLevel_section_exact]
      simp only [code,exprAt_index,he]
    by_contra! h
    apply good
    apply mem_iUnion.mpr
    refine ⟨code,?_,?_⟩
    · change admittedTest fairHaar actualTestLevel fairTestBudget code x
      intro n
      rw [eq n]
      exact mass n
    · apply mem_iInter.mpr
      intro n
      change y ∈ Prod.mk x ⁻¹' actualTestLevel code n
      rw [eq n]
      exact h n

theorem martinLofRelative_borel : MeasurableSet {z : Tape × Tape | MartinLofRelative z.1 z.2} := by
  convert avoidsAllTests_borel fairHaar actualTestLevel actualTestLevel_borel fairTestBudget using 1
  ext z
  exact martinLofRelative_bank_exact z.1 z.2

theorem martinLofRelative_conull (x : Tape) : ∀ᵐ y ∂fairHaar, MartinLofRelative x y := by
  filter_upwards [avoidsAllTests_section_conull fairHaar actualTestLevel fairTestBudget
    fairTestBudget_small x] with y hy
  exact (martinLofRelative_bank_exact x y).mpr hy

#print axioms martinLofRelative_bank_exact
#print axioms martinLofRelative_borel
#print axioms martinLofRelative_conull
end InvariantsUniversality.InvariantChoice.RelativeRandomness
namespace InvariantsUniversality.InvariantChoice.RelativeRandomness

open Set Function Filter MeasureTheory
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.MissingMass (join join_continuous)
open InvariantsUniversality.InvariantChoice.FiniteSlices
  (actualTapeDegreeSame actualTapeDegreeSame_equivalence actualTapeDegreeSame_borel
    actualTapeDegreeSame_countable)
open InvariantsUniversality.JPCube (fairHaar)

/-- Strengthen the witnessing random point to work simultaneously for all
actual raw names of the same input degree. This is still a conull Borel
field, and makes its degree invariance transparent without using any
unproved compiler substitution principle. -/
def classRelativeRandom (x y : Tape) : Prop :=
  ∀ u : Tape, actualTapeDegreeSame x u → MartinLofRelative u y

theorem classRelativeRandom_of_same {x z y : Tape} (h : actualTapeDegreeSame x z) :
    classRelativeRandom x y ↔ classRelativeRandom z y := by
  exact ⟨fun H u E => H u (actualTapeDegreeSame_equivalence.trans h E),
    fun H u E => H u (actualTapeDegreeSame_equivalence.trans
      (actualTapeDegreeSame_equivalence.symm h) E)⟩

theorem classRelativeRandom_implies (x y : Tape) (h : classRelativeRandom x y) :
    MartinLofRelative x y := h x (actualTapeDegreeSame_equivalence.refl x)

theorem classRelativeRandom_borel :
    MeasurableSet {p : Tape × Tape | classRelativeRandom p.1 p.2} := by
  obtain ⟨e,em,ex⟩ := LusinNovikov.exists_total_borel_enumerator
    actualTapeDegreeSame_borel actualTapeDegreeSame_countable
    (fun x => ⟨x, actualTapeDegreeSame_equivalence.refl x⟩)
  rw [show {p : Tape × Tape | classRelativeRandom p.1 p.2} =
      ⋂ n : ℕ, (fun p : Tape × Tape => (e n p.1,p.2)) ⁻¹'
        {p | MartinLofRelative p.1 p.2} by
    ext p
    simp only [mem_ofPred_eq,mem_iInter,mem_preimage]
    constructor
    · intro h n
      exact h _ ((ex _ _).mpr ⟨n,rfl⟩)
    · intro h u hu
      obtain ⟨n,hn⟩ := (ex _ _).mp hu
      exact hn ▸ h n]
  exact MeasurableSet.iInter fun n =>
    martinLofRelative_borel.preimage (((em n).comp measurable_fst).prodMk measurable_snd)

theorem classRelativeRandom_conull (x : Tape) :
    ∀ᵐ y ∂fairHaar, classRelativeRandom x y := by
  change ∀ᵐ y ∂fairHaar, ∀ u ∈ {u | actualTapeDegreeSame x u}, MartinLofRelative u y
  exact (ae_ball_iff (actualTapeDegreeSame_countable x)).mpr
    (fun u _ => martinLofRelative_conull u)

/-- A single raw output and an actual Turing-invariant Borel domain, full
under the given physical translated fair law. No non-Borel ultrafilter
regularity or determinacy is used in this ZFC arm. -/
theorem translatedLebesgue_constant_relative_random (b : Tape) :
    ∃ r : Tape, ∃ D : Set Tape, MeasurableSet D ∧
      (∀ x y, actualTapeDegreeSame x y → (x ∈ D ↔ y ∈ D)) ∧
      (∀ᵐ z ∂fairHaar, join (b,z) ∈ D) ∧
      ∀ x ∈ D, MartinLofRelative x r := by
  let pairMap (p : Tape × Tape) : Tape × Tape := (join (b,p.1),p.2)
  have mp : Measurable pairMap :=
    (join_continuous.measurable.comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd
  have bg : MeasurableSet {p : Tape × Tape | classRelativeRandom (join (b,p.1)) p.2} :=
    classRelativeRandom_borel.preimage mp
  have separated : ∀ᵐ z ∂fairHaar, ∀ᵐ r ∂fairHaar, classRelativeRandom (join (b,z)) r :=
    Eventually.of_forall (fun z => classRelativeRandom_conull (join (b,z)))
  obtain ⟨r,hr⟩ := ((Measure.ae_ae_comm bg).mp separated).exists
  let D : Set Tape := {x | classRelativeRandom x r}
  have mD : MeasurableSet D := classRelativeRandom_borel.preimage (measurable_id.prodMk measurable_const)
  exact ⟨r,D,mD,fun _ _ h => classRelativeRandom_of_same h,hr,
    fun x hx => classRelativeRandom_implies x r hx⟩

#print axioms classRelativeRandom_borel
#print axioms classRelativeRandom_conull
#print axioms translatedLebesgue_constant_relative_random
end InvariantsUniversality.InvariantChoice.RelativeRandomness

namespace InvariantsUniversality.InvariantChoice.RelativeRandomness

open Set Function Filter MeasureTheory
open scoped Classical
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.MissingMass (split join split_join join_continuous)
open InvariantsUniversality.InvariantChoice.FiniteSlices
  (actualTapeDegreeSame actualTapeDegreeSame_equivalence actualTapeDegreeSame_borel
    actualTapeDegreeSame_countable)
open InvariantsUniversality.HyperfiniteFlips (selection_modulo_finite_flips_9_5_1)
open InvariantsUniversality.JPCube (fairHaar)

theorem translated_join_injective (a : Tape) : Injective (fun z => join (a,z)) := by
  intro x y eq
  have sp : split (join (a,x)) = split (join (a,y)) := congrArg split eq
  rw [split_join,split_join] at sp
  exact congrArg Prod.snd sp

private theorem measurable_fst_image_countable_sections
    {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] {P : Set (X × Y)}
    (mP : MeasurableSet P) (countP : ∀ x : X, {y | (x,y) ∈ P}.Countable) :
    MeasurableSet (Prod.fst '' P) := by
  obtain ⟨G,mG,iG,_,un⟩ :=
    LusinNovikov.exists_disjoint_injOn_fst_iUnion_eq_of_countable_sections mP countP
  rw [← un,Set.image_iUnion]
  apply MeasurableSet.iUnion
  intro n
  let q (p : G n) : X := p.1.1
  let _ : StandardBorelSpace (G n) := (mG n).standardBorel
  have mq : Measurable q := measurable_fst.comp measurable_subtype_coe
  have iq : Injective q := fun x y h =>
    Subtype.ext (iG n x.2 y.2 h)
  have eq : Prod.fst '' G n = range q := by
    ext x
    exact ⟨fun ⟨u,hu,e⟩ => ⟨⟨u,hu⟩,e⟩,fun ⟨u,e⟩ => ⟨u.1,u.2,e⟩⟩
  rw [eq]
  exact (mq.measurableEmbedding iq).measurableSet_range

/-- The literal pullback of actual Turing equivalence along the original
translation, restricted to the actual supplied Borel domain. -/
def translatedTuringSetoid (a : Tape) (Z : Set Tape) : Setoid Z where
  r u v := actualTapeDegreeSame (join (a,u.1)) (join (a,v.1))
  iseqv :=
    ⟨fun _ => actualTapeDegreeSame_equivalence.refl _,
      fun h => actualTapeDegreeSame_equivalence.symm h,
      fun h k => actualTapeDegreeSame_equivalence.trans h k⟩

/-- Actual category selection below the genuine generic-hyperfiniteness
gate. A Lusin–Novikov chart finds one actual raw name in the restriction.
Neither executable choice of an oracle index nor an extra AD premise is
needed for this purely Borel selection step. -/
theorem translated_category_relative_random_of_hyperfinite_restriction (a : Tape) (Z : Set Tape)
    (mZ : MeasurableSet Z) (hyper : DJK.Hyperfinite (translatedTuringSetoid a Z)) :
    ∃ f : Tape → Tape, Measurable f ∧
      (∀ x y, actualTapeDegreeSame x y → TauCeti.eZero (f x) (f y)) ∧
      ∃ D : Set Tape, MeasurableSet D ∧
        (∀ x y, actualTapeDegreeSame x y → (x ∈ D ↔ y ∈ D)) ∧
        (∀ z ∈ Z, join (a,z) ∈ D) ∧
        ∀ x ∈ D, MartinLofRelative x (f x) := by
  let _ : StandardBorelSpace Z := mZ.standardBorel
  let P : Set (Z × Tape) := {p | classRelativeRandom (join (a,p.1.1)) p.2}
  let joinPair (p : Z × Tape) : Tape × Tape := (join (a,p.1.1),p.2)
  have mJoinPair : Measurable joinPair :=
    (join_continuous.measurable.comp
      (measurable_const.prodMk (measurable_subtype_coe.comp measurable_fst))).prodMk measurable_snd
  have mP : MeasurableSet P := classRelativeRandom_borel.preimage mJoinPair
  have pP (z : Z) : 0 < fairHaar (Prod.mk z ⁻¹' P) := by
    have fill : ∀ᵐ y ∂fairHaar, y ∈ Prod.mk z ⁻¹' P := classRelativeRandom_conull (join (a,z.1))
    have fm : fairHaar (Prod.mk z ⁻¹' P) = 1 :=
      (measure_of_measure_compl_eq_zero (ae_iff.mp fill)).trans measure_univ
    rw [fm]
    exact zero_lt_one
  obtain ⟨g,mg,gP,gE⟩ := selection_modulo_finite_flips_9_5_1 hyper mP pP
  let T : Set (Tape × Tape) := {p | p.2 ∈ Z ∧ actualTapeDegreeSame (join (a,p.2)) p.1}
  have mT : MeasurableSet T :=
    (mZ.preimage measurable_snd).inter
      (actualTapeDegreeSame_borel.preimage
        ((join_continuous.measurable.comp (measurable_const.prodMk measurable_snd)).prodMk measurable_fst))
  have countT (x : Tape) : {z | (x,z) ∈ T}.Countable :=
    ((actualTapeDegreeSame_countable x).preimage (translated_join_injective a)).mono
      (fun _ h => actualTapeDegreeSame_equivalence.symm h.2)
  let D := Prod.fst '' T
  have mD : MeasurableSet D := measurable_fst_image_countable_sections mT countT
  let _ : StandardBorelSpace D := mD.standardBorel
  have inD (x : Tape) : x ∈ D ↔ ∃ z ∈ Z, actualTapeDegreeSame (join (a,z)) x := by
    constructor
    · rintro ⟨⟨x',z⟩,hz,rfl⟩
      exact ⟨z,hz.1,hz.2⟩
    · rintro ⟨z,hz,h⟩
      exact ⟨(x,z),⟨hz,h⟩,rfl⟩
  have invariant (x y : Tape) (h : actualTapeDegreeSame x y) : x ∈ D ↔ y ∈ D := by
    refine ⟨fun hx => ?_,fun hy => ?_⟩
    · obtain ⟨z,hz,hr⟩ := (inD x).mp hx
      exact (inD y).mpr ⟨z,hz,actualTapeDegreeSame_equivalence.trans hr h⟩
    · obtain ⟨z,hz,hr⟩ := (inD y).mp hy
      exact (inD x).mpr ⟨z,hz,actualTapeDegreeSame_equivalence.trans hr
        (actualTapeDegreeSame_equivalence.symm h)⟩
  let E : Set (D × Z) := {p | actualTapeDegreeSame (join (a,p.2.1)) p.1.1}
  have mE : MeasurableSet E :=
    actualTapeDegreeSame_borel.preimage
      ((join_continuous.measurable.comp (measurable_const.prodMk
        (measurable_subtype_coe.comp measurable_snd))).prodMk
        (measurable_subtype_coe.comp measurable_fst))
  have countE (x : D) : {z | (x,z) ∈ E}.Countable :=
    ((countT x.1).preimage Subtype.val_injective).mono
      (fun z hz => show (x.1,z.1) ∈ T from ⟨z.2,hz⟩)
  have each (x : D) : ∃ z, (x,z) ∈ E := by
    obtain ⟨z,hz,hr⟩ := (inD x.1).mp x.2
    exact ⟨⟨z,hz⟩,hr⟩
  obtain ⟨q,mq,qSpec⟩ := LusinNovikov.exists_total_borel_enumerator mE countE each
  have qOK (x : D) : actualTapeDegreeSame (join (a,(q 0 x).1)) x.1 :=
    (qSpec x (q 0 x)).mpr ⟨0,rfl⟩
  let act : D → Tape := g ∘ q 0
  let zero : Tape := fun _ => false
  let f : Tape → Tape := extend Subtype.val act (fun _ => zero)
  have mf : Measurable f := (MeasurableEmbedding.subtype_coe mD).measurable_extend
    (mg.comp (mq 0)) measurable_const
  have f_on (x : D) : f x.1 = g (q 0 x) :=
    Subtype.val_injective.extend_apply act _ x
  have f_off (x : Tape) (hx : x ∉ D) : f x = zero :=
    extend_apply' act _ x (fun h => by obtain ⟨u,e⟩ := h; exact hx (e ▸ u.2))
  refine ⟨f,mf,?_,D,mD,invariant,fun z hz => (inD _).mpr
    ⟨z,hz,actualTapeDegreeSame_equivalence.refl _⟩,?_⟩
  · intro x y eq
    by_cases hx : x ∈ D
    · have hy := (invariant x y eq).mp hx
      let xD : D := ⟨x,hx⟩
      let yD : D := ⟨y,hy⟩
      rw [show f x = g (q 0 xD) from f_on xD,show f y = g (q 0 yD) from f_on yD]
      apply gE
      exact actualTapeDegreeSame_equivalence.trans
        (actualTapeDegreeSame_equivalence.trans (qOK xD) eq)
        (actualTapeDegreeSame_equivalence.symm (qOK yD))
    · have hy : y ∉ D := fun h => hx ((invariant x y eq).mpr h)
      rw [f_off x hx,f_off y hy]
  · intro x hx
    let xD : D := ⟨x,hx⟩
    rw [show f x = g (q 0 xD) from f_on xD]
    have random : classRelativeRandom (join (a,(q 0 xD).1)) (g (q 0 xD)) := gP _
    exact classRelativeRandom_implies _ _ ((classRelativeRandom_of_same (qOK xD)).mp random)

#print axioms translated_category_relative_random_of_hyperfinite_restriction
end InvariantsUniversality.InvariantChoice.RelativeRandomness

namespace InvariantsUniversality.InvariantChoice.RelativeRandomness

open Set Function Filter MeasureTheory Topology
open scoped Classical
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.MissingMass (join)
open InvariantsUniversality.Chapter8.LocalSelection (firstIndex firstIndex_spec firstIndex_measurable)
open InvariantsUniversality.InvariantChoice.FiniteSlices (actualTapeDegreeSame)
open InvariantsUniversality.JPCube (fairHaar)

private theorem nat_bank_lookup_measurable {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {q : ℕ → X → Y} (mq : ∀ n, Measurable (q n))
    {k : X → ℕ} (mk : Measurable k) :
    Measurable (fun x => q (k x) x) := by
  intro S hS
  rw [show (fun x => q (k x) x) ⁻¹' S = ⋃ n : ℕ, (k ⁻¹' {n}) ∩ (q n ⁻¹' S) by
    ext x
    constructor
    · intro h
      exact mem_iUnion.mpr ⟨k x,rfl,h⟩
    · intro h
      obtain ⟨n,hn,hq⟩ := mem_iUnion.mp h
      change q (k x) x ∈ S
      rw [show k x = n from hn]
      exact hq]
  exact MeasurableSet.iUnion (fun n => (mk (measurableSet_singleton n)).inter (mq n hS))

/-- The original ZFC meaning of the two translated tests on a Borel set:
actual residual or actual coin-conull pullback, without global AD. -/
inductive PhysicalTranslatedLaw where
  | category (base : Tape)
  | lebesgue (base : Tape)

def FullForPhysicalLaw (L : PhysicalTranslatedLaw) (D : Set Tape) : Prop :=
  match L with
  | .category a => ∀ᶠ z in residual Tape, join (a,z) ∈ D
  | .lebesgue a => ∀ᵐ z ∂fairHaar, join (a,z) ∈ D

theorem FullForPhysicalLaw.mono {L : PhysicalTranslatedLaw} {D D' : Set Tape}
    (hD : FullForPhysicalLaw L D) (sub : D ⊆ D') : FullForPhysicalLaw L D' := by
  rcases L with ⟨a⟩ | ⟨a⟩
  · change (∀ᶠ z in residual Tape, join (a,z) ∈ D) at hD
    change ∀ᶠ z in residual Tape, join (a,z) ∈ D'
    exact Filter.Eventually.mono hD (fun _ hz => sub hz)
  · change (∀ᵐ z ∂fairHaar, join (a,z) ∈ D) at hD
    change ∀ᵐ z ∂fairHaar, join (a,z) ∈ D'
    exact Filter.Eventually.mono hD (fun _ hz => sub hz)

/-- A local Borel solution genuinely compatible with Turing classes on
its invariant domain. Nothing is assumed of the values off that domain. -/
structure RelativeRandomPatch where
  domain : Set Tape
  output : Tape → Tape
  domain_borel : MeasurableSet domain
  invariant : ∀ x y, actualTapeDegreeSame x y → (x ∈ domain ↔ y ∈ domain)
  output_borel : Measurable output
  respect : ∀ x ∈ domain, ∀ y ∈ domain, actualTapeDegreeSame x y →
    TauCeti.eZero (output x) (output y)
  random : ∀ x ∈ domain, MartinLofRelative x (output x)

private def emptyPatch : RelativeRandomPatch :=
  ⟨∅,fun _ _ => false,MeasurableSet.empty,fun _ _ _ => Iff.rfl,
    measurable_const,fun _ h => h.elim,fun _ h => h.elim⟩

/-- One actual Borel function, a single invariant Borel good set, and
simultaneous full pullback for every member of the given countable list.
The least applicable index is unchanged on Turing classes. -/
theorem combine_relative_random_patches (P : ℕ → RelativeRandomPatch) :
    ∃ f : Tape → Tape, Measurable f ∧
      (∀ x y, actualTapeDegreeSame x y → TauCeti.eZero (f x) (f y)) ∧
      ∃ D : Set Tape, MeasurableSet D ∧
        (∀ x y, actualTapeDegreeSame x y → (x ∈ D ↔ y ∈ D)) ∧
        (∀ n, (P n).domain ⊆ D) ∧
        ∀ x ∈ D, MartinLofRelative x (f x) := by
  let D : Set Tape := ⋃ n : ℕ, (P n).domain
  let T (x : Tape) (n : ℕ) : Prop := x ∈ (P n).domain
  let k := firstIndex T
  let f := D.piecewise (fun x => (P (k x)).output x) (fun _ _ => false)
  have mD : MeasurableSet D := MeasurableSet.iUnion (fun n => (P n).domain_borel)
  have mK : Measurable k := firstIndex_measurable T (fun n => (P n).domain_borel)
  have mOut : Measurable (fun x => (P (k x)).output x) :=
    nat_bank_lookup_measurable (fun n => (P n).output_borel) mK
  have mf : Measurable f := Measurable.piecewise mD mOut measurable_const
  have sub (n : ℕ) : (P n).domain ⊆ D := subset_iUnion (fun n => (P n).domain) n
  have inv (x y : Tape) (H : actualTapeDegreeSame x y) : x ∈ D ↔ y ∈ D := by
    simp only [D,mem_iUnion]
    exact exists_congr (fun n => (P n).invariant _ _ H)
  have same (x y : Tape) (H : actualTapeDegreeSame x y) : k x = k y := by
    have Txy : T x = T y :=
      funext (fun n => propext ((P n).invariant x y H))
    let pick (A : ℕ → Prop) : ℕ := if h : ∃ n, A n then Nat.find h else 0
    exact congrArg pick Txy
  have selected (x : Tape) (h : x ∈ D) : x ∈ (P (k x)).domain :=
    firstIndex_spec T x (mem_iUnion.mp h)
  have f_eq (x : Tape) (h : x ∈ D) : f x = (P (k x)).output x :=
    Set.piecewise_eq_of_mem D _ _ h
  refine ⟨f,mf,?_,D,mD,inv,sub,?_⟩
  · intro x y H
    by_cases hx : x ∈ D
    · have hy := (inv x y H).mp hx
      have hy' : y ∈ (P (k x)).domain := by
        rw [same x y H]
        exact selected y hy
      rw [f_eq x hx,f_eq y hy,← same x y H]
      exact (P (k x)).respect _ (selected x hx) _ hy' H
    · have hy : y ∉ D := fun hy => hx ((inv x y H).mpr hy)
      rw [show f x = (fun _ => false) from Set.piecewise_eq_of_notMem D _ _ hx,
        show f y = (fun _ => false) from Set.piecewise_eq_of_notMem D _ _ hy]
  · intro x hx
    rw [f_eq x hx]
    exact (P (k x)).random x (selected x hx)

/-- Final countable list assembly. The later printed wrapper discharges
the category premise using the actual generic-hyperfiniteness theorem. -/
theorem random_for_all_translated_laws_of_actual_generic_hyperfinite
    (H : ∀ a : Tape, ∃ Z : Set Tape, MeasurableSet Z ∧ Z ∈ residual Tape ∧
      DJK.Hyperfinite (translatedTuringSetoid a Z))
    (L : ℕ → Option PhysicalTranslatedLaw) :
    ∃ f : Tape → Tape, Measurable f ∧
      (∀ x y, actualTapeDegreeSame x y → TauCeti.eZero (f x) (f y)) ∧
      ∃ D : Set Tape, MeasurableSet D ∧
        (∀ x y, actualTapeDegreeSame x y → (x ∈ D ↔ y ∈ D)) ∧
        (∀ n W, L n = some W → FullForPhysicalLaw W D) ∧
        ∀ x ∈ D, MartinLofRelative x (f x) := by
  have one (l : Option PhysicalTranslatedLaw) : ∃ P : RelativeRandomPatch,
      ∀ W, l = some W → FullForPhysicalLaw W P.domain := by
    rcases l with _ | ⟨a | a⟩
    · refine ⟨emptyPatch,?_⟩
      intro W impossible
      cases impossible
    · obtain ⟨Z,mZ,large,hy⟩ := H a
      obtain ⟨f,mf,flip,D,mD,inv,contain,rand⟩ :=
        translated_category_relative_random_of_hyperfinite_restriction a Z mZ hy
      refine ⟨⟨D,f,mD,inv,mf,fun x _ y _ h => flip x y h,rand⟩,fun W eq => ?_⟩
      cases Option.some.inj eq
      change ∀ᶠ z in residual Tape, join (a,z) ∈ D
      exact Filter.Eventually.mono (show ∀ᶠ z in residual Tape, z ∈ Z from large)
        (fun z hz => contain z hz)
    · obtain ⟨r,D,mD,inv,full,rand⟩ := translatedLebesgue_constant_relative_random a
      refine ⟨⟨D,fun _ => r,mD,inv,measurable_const,fun _ _ _ _ _ => TauCeti.eZero.refl _,rand⟩,
        fun W eq => ?_⟩
      cases Option.some.inj eq
      exact full
  choose P full using fun n => one (L n)
  obtain ⟨f,mf,flip,D,mD,inv,sub,rand⟩ := combine_relative_random_patches P
  exact ⟨f,mf,flip,D,mD,inv,fun n W h => FullForPhysicalLaw.mono (full n W h) (sub n),rand⟩

#print axioms combine_relative_random_patches
#print axioms random_for_all_translated_laws_of_actual_generic_hyperfinite
end InvariantsUniversality.InvariantChoice.RelativeRandomness

namespace InvariantsUniversality.InvariantChoice.RelativeRandomness

open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Classical
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.MissingMass (join join_continuous)
open InvariantsUniversality.InvariantChoice.FiniteSlices
  (actualTapeDegreeSame actualTapeDegreeSame_equivalence actualTapeDegreeSame_borel
    actualTapeDegreeSame_countable)
open InvariantsUniversality.InvariantChoice.GenericHyperfinite

private theorem original_Cantor_zero_dimensional : ZeroDimensionalSpace Tape := by
  apply ZeroDimensionalSpace.of_isTopologicalBasis
    (u := {s : Set Tape | ∃ (x : Tape) (n : ℕ), s = PiNat.cylinder x n})
  · rintro s ⟨x,n,rfl⟩
    refine ⟨?_,PiNat.isOpen_cylinder (fun _ : ℕ => Bool) x n⟩
    rw [PiNat.cylinder_eq_pi]
    exact isClosed_set_pi (fun _ _ => isClosed_singleton)
  · exact PiNat.isTopologicalBasis_cylinders (fun _ : ℕ => Bool)

private def fullTranslatedTuringSetoid (a : Tape) : Setoid Tape where
  r x y := actualTapeDegreeSame (join (a,x)) (join (a,y))
  iseqv := ⟨fun _ => actualTapeDegreeSame_equivalence.refl _,
    fun h => actualTapeDegreeSame_equivalence.symm h,
    fun h g => actualTapeDegreeSame_equivalence.trans h g⟩

private theorem fullTranslatedTuringSetoid_borel (a : Tape) :
    MeasurableSet {p : Tape × Tape | (fullTranslatedTuringSetoid a) p.1 p.2} :=
  actualTapeDegreeSame_borel.preimage
    ((join_continuous.measurable.comp (measurable_const.prodMk measurable_fst)).prodMk
      (join_continuous.measurable.comp (measurable_const.prodMk measurable_snd)))

private theorem fullTranslatedTuringSetoid_countable (a x : Tape) :
    {y | (fullTranslatedTuringSetoid a) x y}.Countable := by
  exact (actualTapeDegreeSame_countable (join (a,x))).preimage (translated_join_injective a)

/-- The actual pullback relation on the original translated tape has
its residual Borel hyperfinite restriction, with no extra premise. -/
theorem physical_translated_Turing_generically_hyperfinite (a : Tape) :
    ∃ Z : Set Tape, MeasurableSet Z ∧ Z ∈ residual Tape ∧
      DJK.Hyperfinite (translatedTuringSetoid a Z) := by
  let _ : ZeroDimensionalSpace Tape := original_Cantor_zero_dimensional
  obtain ⟨Z,mZ,rZ,hy⟩ := countable_borel_equiv_generically_hyperfinite_direct
    (fullTranslatedTuringSetoid a) (fullTranslatedTuringSetoid_borel a)
    (fullTranslatedTuringSetoid_countable a)
  have congr : Setoid.comap (Subtype.val : Z → Tape) (fullTranslatedTuringSetoid a) =
      translatedTuringSetoid a Z :=
    Setoid.ext fun _ _ => Iff.rfl
  exact ⟨Z,mZ,rZ,congr ▸ hy⟩

/-- The printed ZFC Proposition 8.6.4. The actual Borel domain is full
for every listed translated physical law, and arbitrary equivalent raw
inputs have eventually equal outputs on the whole real line. -/
theorem printed_generic_relative_random_8_6_4 (L : ℕ → Option PhysicalTranslatedLaw) :
    ∃ f : Tape → Tape, Measurable f ∧
      (∀ x y, actualTapeDegreeSame x y → TauCeti.eZero (f x) (f y)) ∧
      ∃ D : Set Tape, MeasurableSet D ∧
        (∀ x y, actualTapeDegreeSame x y → (x ∈ D ↔ y ∈ D)) ∧
        (∀ n W, L n = some W → FullForPhysicalLaw W D) ∧
        ∀ x ∈ D, MartinLofRelative x (f x) :=
  random_for_all_translated_laws_of_actual_generic_hyperfinite
    physical_translated_Turing_generically_hyperfinite L

#print axioms physical_translated_Turing_generically_hyperfinite
#print axioms printed_generic_relative_random_8_6_4
end InvariantsUniversality.InvariantChoice.RelativeRandomness

