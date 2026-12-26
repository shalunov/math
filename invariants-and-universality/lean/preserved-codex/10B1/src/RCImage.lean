import RCGenerated
import MeasureGeometry
import Mathlib.Probability.ConditionalProbability
open Set Function Filter MeasureTheory
open scoped ENNReal Classical
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.GregoryFragment (ValueList EnumerationTest)
open InvariantsUniversality.HomogeneousHost
open EastonGround
noncomputable section
namespace InvariantsUniversality.RandomCollapse10B1
open InvariantsAndUniversality.MeasureGeometry
open ProbabilityTheory

variable (z : TapeName) (μ : Measure Cantor) [IsProbabilityMeasure μ]

open EventMeasureAlgebra

def eventMap (u : EventMeasureAlgebra μ) : RO := ev z (rep u)

omit [IsProbabilityMeasure μ] in
theorem class_rep (u : EventMeasureAlgebra μ) : ofSet μ (rep_measurable u) = u :=
  Subtype.ext (rep_restrict u).symm

omit [IsProbabilityMeasure μ] in
theorem ev_le_of_class (hr : randomBoolean μ z = ⊤) {A D : Set Cantor}
    (m : MeasurableSet A) (n : MeasurableSet D) (h : ofSet μ m ≤ ofSet μ n) :
    ev z A ≤ ev z D :=
  (ev_sdiff z m n).mp ((random_iff _ _).mp hr _ (m.diff n)
    (ae_le_set.mp ((restrict_le_iff_event_aeLE μ m n).mp h)))

omit [IsProbabilityMeasure μ] in
theorem eventMap_ofSet (hr : randomBoolean μ z = ⊤) {A : Set Cantor} (m : MeasurableSet A) :
    eventMap z μ (ofSet μ m) = ev z A := by
  let u := ofSet μ m
  exact le_antisymm
    (ev_le_of_class z μ hr (rep_measurable u) m (class_rep μ u).le)
    (ev_le_of_class z μ hr m (rep_measurable u) (class_rep μ u).ge)

theorem eventMap_compl (hr : randomBoolean μ z = ⊤) (u : EventMeasureAlgebra μ) :
    eventMap z μ uᶜ = (eventMap z μ u)ᶜ :=
  (eventMap_ofSet z μ hr (rep_measurable u).compl).trans (ev_compl z (rep_measurable u))

/-- In a finite law each union needed for the complete image is realized by
a countable essential subunion, even if the original union is nonmeasurable. -/
theorem ev_sup (hr : randomBoolean μ z = ⊤) {I : Type} (A : I → Set Cantor)
    (m : ∀ i, MeasurableSet (A i)) :
    ∃ (D : Set Cantor) (mD : MeasurableSet D), ofSet μ mD = (⨆ i, ofSet μ (m i)) ∧
      ev z D = ⨆ i, ev z (A i) := by
  obtain ⟨J,hJ,cover⟩ := finiteMeasure_countable_essential_cover μ A m
  let _ : Countable J := hJ.to_subtype
  let D := ⋃ j : J, A j
  have mD : MeasurableSet D := .iUnion (fun j : J => m j)
  refine ⟨D,mD,?_,le_antisymm ?_ (iSup_le fun i => ?_)⟩
  · let v := ⨆ i, ofSet μ (m i)
    refine le_antisymm ?_ (iSup_le fun i =>
      (restrict_le_iff_event_aeLE μ (m i) mD).mpr (ae_le_set.mpr (cover i)))
    change μ.restrict D ≤ v.val
    rw [rep_restrict v]
    apply Measure.restrict_mono_ae
    have small (j : J) : A j ≤ᵐ[μ] rep v := by
      apply (restrict_le_iff_event_aeLE μ (m j) (rep_measurable v)).mp
      rw [← rep_restrict v]
      exact (show ofSet μ (m j) ≤ v from le_iSup (fun i => ofSet μ (m i)) j.val)
    filter_upwards [ae_all_iff.mpr small] with r hr hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    exact hr j hj
  · rw [show ev z D = _ from ev_countable z (A := fun j : J => A j) (fun j => m j)]
    exact iSup_le fun j => le_iSup (fun i => ev z (A i)) j.val
  · exact (ev_sdiff z (m i) mD).mp ((random_iff _ _).mp hr _ ((m i).diff mD) (cover i))


theorem eventMap_sup (hr : randomBoolean μ z = ⊤) {I : Type} (u : I → EventMeasureAlgebra μ) :
    eventMap z μ (⨆ i, u i) = ⨆ i, eventMap z μ (u i) := by
  obtain ⟨D,mD,e,hD⟩ := ev_sup z μ hr (fun i => rep (u i)) (fun i => rep_measurable _)
  simp_rw [class_rep] at e
  rw [← e,eventMap_ofSet z μ hr mD]
  exact hD

theorem eventMap_range (hr : randomBoolean μ z = ⊤) :
    generated z = range (eventMap z μ) := by
  have c : ClosedBA (range (eventMap z μ)) := by
    constructor
    · rintro _ ⟨u,rfl⟩
      exact ⟨uᶜ,eventMap_compl z μ hr u⟩
    · intro U hU
      choose u e using fun i : U => hU i.2
      refine ⟨_,(eventMap_sup z μ hr u).trans ?_⟩
      simp_rw [e]
      exact (sSup_eq_iSup' U).symm
  ext a
  refine ⟨fun h => h _ c (fun k => ⟨_,(eventMap_ofSet z μ hr (bit_meas k)).trans
    (ev_bit z k)⟩),?_⟩
  rintro ⟨u,rfl⟩
  exact ev_gen z (rep_measurable u)

theorem gen_range (hr : randomBoolean μ z = ⊤) :
    generated z = {a | ∃ A, MeasurableSet A ∧ ev z A = a} := by
  rw [eventMap_range z μ hr]
  ext a
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨rep u, rep_measurable u,rfl⟩
  · rintro ⟨A,m,rfl⟩
    exact ⟨_,eventMap_ofSet z μ hr m⟩

/-- A generator of the kernel, expressed as a single measurable ground event.
The equality of its Boolean value to zero follows by a countable subjoin. -/
theorem kernel_principal :
    ∃ K : Set Cantor, MeasurableSet K ∧ ev z K = ⊥ ∧
      ∀ A, MeasurableSet A → ev z A = ⊥ → μ (A \ K) = 0 := by
  let I := {A : Set Cantor // MeasurableSet A ∧ ev z A = ⊥}
  obtain ⟨J,hJ,h⟩ := finiteMeasure_countable_essential_cover μ
    (fun i : I => i.val) (fun i => i.2.1)
  let _ : Countable J := hJ.to_subtype
  have m (i : J) := i.val.property.1
  exact ⟨_,MeasurableSet.iUnion m, (ev_countable z m).trans
    (le_bot_iff.mp (iSup_le fun i => i.val.property.2.le)),fun A hA e => h ⟨A,hA,e⟩⟩

theorem faithful_law (hr : randomBoolean μ z = ⊤) [NullSingletonClass μ] :
    ∃ ν : Measure Cantor, IsProbabilityMeasure ν ∧ NullSingletonClass ν ∧
      ∀ A, MeasurableSet A → (ν A = 0 ↔ ev z A = ⊥) := by
  obtain ⟨K,m,hk,h⟩ := kernel_principal z μ
  have p : μ Kᶜ ≠ 0 := by
    intro hn
    have e := (random_iff _ _).mp hr _ m.compl hn
    rw [ev_compl _ m,hk,compl_bot] at e
    exact ro_ne e
  refine ⟨cond μ Kᶜ,cond_isProbabilityMeasure p,⟨fun a =>
    cond_absolutelyContinuous (measure_singleton a)⟩,?_⟩
  intro A mA
  rw [cond_apply m.compl, mul_eq_zero,or_iff_right (ENNReal.inv_ne_zero.mpr (measure_ne_top μ _)),
    inter_comm,← sdiff_eq]
  refine ⟨fun hz => ?_,h A mA⟩
  have le := (ev_sdiff z mA m).mp ((random_iff _ _).mp hr _ (mA.diff m) hz)
  exact le_bot_iff.mp (le.trans hk.le)

omit [IsProbabilityMeasure μ] in
theorem ev_order (faith : ∀ A, MeasurableSet A → (μ A = 0 ↔ ev z A = ⊥))
    {A D : Set Cantor} (m : MeasurableSet A) (n : MeasurableSet D) :
    ev z A ≤ ev z D ↔ EventMeasureAlgebra.ofSet μ m ≤ EventMeasureAlgebra.ofSet μ n := by
  rw [← ev_sdiff z m n, ← faith _ (m.diff n), ← ae_le_set, ← restrict_le_iff_event_aeLE μ m n]
  rfl

/-- The isomorphism sends every event class to its actual test value. -/
theorem faithful_iso (faith : ∀ A, MeasurableSet A → (μ A = 0 ↔ ev z A = ⊥)) :
    ∃ E : EventMeasureAlgebra μ ≃o ↥(generated z),
      ∀ A (m : MeasurableSet A), (E (EventMeasureAlgebra.ofSet μ m)).val = ev z A := by
  let F : EventMeasureAlgebra μ → ↥(generated z) := fun u =>
    ⟨_,ev_gen z (EventMeasureAlgebra.rep_measurable u)⟩
  have rep (u : EventMeasureAlgebra μ) :
      EventMeasureAlgebra.ofSet μ (EventMeasureAlgebra.rep_measurable u) = u :=
    Subtype.ext (EventMeasureAlgebra.rep_restrict u).symm
  have order (u v : EventMeasureAlgebra μ) : F u ≤ F v ↔ u ≤ v := by
    change ev z (EventMeasureAlgebra.rep u) ≤ ev z (EventMeasureAlgebra.rep v) ↔ _
    rw [ev_order z μ faith (EventMeasureAlgebra.rep_measurable _) (EventMeasureAlgebra.rep_measurable _),
      rep,rep]
  have act (A : Set Cantor) (m : MeasurableSet A) :
      (F (EventMeasureAlgebra.ofSet μ m)).val = ev z A := by
    let u := EventMeasureAlgebra.ofSet μ m
    have t := EventMeasureAlgebra.rep_measurable u
    exact le_antisymm ((ev_order z μ faith t m).mpr (rep u).le)
      ((ev_order z μ faith m t).mpr (rep u).ge)
  have inj : Injective F := fun u v h =>
    le_antisymm ((order u v).mp h.le) ((order v u).mp h.ge)
  let e : EventMeasureAlgebra μ ↪o ↥(generated z) :=
    ⟨⟨F,inj⟩,fun {a b} => order a b⟩
  refine ⟨OrderIso.ofSurjective e ?_,act⟩
  rintro ⟨a,ha⟩
  rw [gen_range z μ ((random_iff _ _).mpr fun A m => (faith A m).mp)] at ha
  obtain ⟨A,m,h⟩ := ha
  exact ⟨EventMeasureAlgebra.ofSet μ m,Subtype.ext ((act A m).trans h)⟩
end InvariantsUniversality.RandomCollapse10B1
