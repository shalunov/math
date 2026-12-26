import IU1073Actual
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.MeasureTheory.Group.Action

/-! Invariants and Universality, Corollary 10.7.4 (new:dec:thomas322).
See also Thomas, Popa superrigidity and countable Borel equivalence relations,
§2.2 and Definitions 3.21, 4.1 and 4.5. -/

namespace IU1074

open Set MeasureTheory
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.Chapter8.ClassHitTests (fairHaar_atomless)
open InvariantsUniversality.InvariantChoice.FiniteSlices

variable {Y : Type} [MeasurableSpace Y]

def IsCBER (F : Y → Y → Prop) : Prop :=
  Equivalence F ∧ MeasurableSet {p : Y × Y | F p.1 p.2} ∧ ∀ y, {z | F y z}.Countable

def restriction (F : Y → Y → Prop) (D : Set Y) (u v : D) : Prop := F u.val v.val

/-- Weak reducibility requires a countable-to-one Borel homomorphism. -/
def WeaklyUniversal (F : Y → Y → Prop) : Prop :=
  ∀ {X : Type} [MeasurableSpace X] [StandardBorelSpace X] (E : X → X → Prop),
    IsCBER E → ∃ f : X → Y, Measurable f ∧ (∀ u, {x | f x = u}.Countable) ∧
      ∀ x z, E x z → F (f x) (f z)

/-- Ordinary Borel reductions must also reflect equivalence. -/
def Universal (F : Y → Y → Prop) : Prop :=
  ∀ {X : Type} [MeasurableSpace X] [StandardBorelSpace X] (E : X → X → Prop),
    IsCBER E → ∃ f : X → Y, Measurable f ∧ ∀ x z, E x z ↔ F (f x) (f z)

/-- A countable Borel action generating F preserves ν, and F-invariant Borel
sets have measure zero or one. For a countable discrete group, Borelness of
each translation is exactly the measurability of the action. -/
def InvariantErgodic (F : Y → Y → Prop) (ν : Measure Y) : Prop :=
  (∃ (Γ : Type) (_ : Group Γ) (_ : MulAction Γ Y),
    Countable Γ ∧ MeasurableConstSMul Γ Y ∧ SMulInvariantMeasure Γ Y ν ∧
    ∀ y z, F y z ↔ ∃ g : Γ, g • y = z) ∧
  ∀ A : Set Y, MeasurableSet A → (∀ y z, F y z → (y ∈ A ↔ z ∈ A)) →
    ν A = 0 ∨ ν A = 1

/-- Thomas's Definition 3.21, with the witnessing probability quantified.
Every full-measure Borel set is tested, including non-invariant ones. -/
def StronglyUniversal (F : Y → Y → Prop) : Prop :=
  ∃ ν : Measure Y, IsProbabilityMeasure ν ∧ InvariantErgodic F ν ∧
    ∀ D : Set Y, MeasurableSet D → ν D = 1 → Universal (restriction F D)

theorem Universal.weaklyUniversal {F : Y → Y → Prop} (h : Universal F) :
    WeaklyUniversal F := by
  intro X mX sX E hE
  obtain ⟨f, mf, red⟩ := h E hE
  refine ⟨f, mf, ?_, fun x z => (red x z).mp⟩
  intro u
  by_cases hu : ∃ x, f x = u
  · obtain ⟨x, rfl⟩ := hu
    apply (hE.2.2 x).mono
    intro z hz
    change f z = f x at hz
    exact (red x z).mpr (hz.symm ▸ (red x x).mp (hE.1.refl x))
  · exact Set.countable_empty.mono fun x hx => hu ⟨x, hx⟩

theorem IsCBER.restrict {F : Y → Y → Prop} (h : IsCBER F) (D : Set Y) :
    IsCBER (restriction F D) := by
  refine ⟨⟨fun x => h.1.refl x.val, fun hxy => h.1.symm hxy,
    fun hxy hyz => h.1.trans hxy hyz⟩, ?_, fun y => (h.2.2 y.val).preimage Subtype.val_injective⟩
  exact h.2.1.preimage ((measurable_subtype_coe.comp measurable_fst).prodMk
    (measurable_subtype_coe.comp measurable_snd))

variable [StandardBorelSpace Y]

/-- A single omitted tape rules out even a weak map from Turing equivalence. -/
theorem no_weak_map
    (F : Y → Y → Prop) (hF : Equivalence F)
    (mF : MeasurableSet {p : Y × Y | F p.1 p.2})
    (cF : ∀ y, {z | F y z}.Countable) (ν : Measure Y) [IsProbabilityMeasure ν] :
    ∃ D : Set Y, MeasurableSet D ∧ ν Dᶜ = 0 ∧
      (∀ y z, F y z → (y ∈ D ↔ z ∈ D)) ∧
      ¬ ∃ f : Cantor → D, Measurable f ∧ (∀ u, {x | f x = u}.Countable) ∧
        ∀ x z, actualTapeDegreeSame x z → F (f x).val (f z).val := by
  obtain ⟨ψ, mψ, inv, recover⟩ :=
    payload_on_standard_borel payload1072_for_dichotomy F hF mF cF
  let atoms (i : ℕ) := {b : Cantor | 0 < ν (ψ i ⁻¹' {b})}
  have small : (⋃ i, atoms i).Countable := by
    refine countable_iUnion fun i => Measure.countable_meas_pos_of_disjoint_iUnion
      (μ := ν) (As := fun b : Cantor => ψ i ⁻¹' {b})
      (fun b => (mψ i) (measurableSet_singleton b)) ?_
    exact fun _ _ h => Disjoint.preimage (ψ i) (disjoint_singleton.mpr h)
  let : NullSingletonClass fairHaar := fairHaar_atomless
  obtain ⟨b, hb⟩ := (measure_eq_zero_iff_ae_notMem.mp (small.measure_zero fairHaar)).exists
  let U := ⋃ i, ψ i ⁻¹' {b}
  have mU : MeasurableSet U := MeasurableSet.iUnion fun i => (mψ i) (measurableSet_singleton b)
  have nU : ν U = 0 := measure_iUnion_null fun i =>
    nonpos_iff_eq_zero.mp (not_lt.mp fun hi => hb (mem_iUnion.mpr ⟨i, hi⟩))
  have hit (y : Y) : y ∈ U ↔ b ∈ range (fun i => ψ i y) := mem_iUnion
  refine ⟨Uᶜ, mU.compl, by rwa [compl_compl], ?_, ?_⟩
  · intro y z hyz
    change y ∉ U ↔ z ∉ U
    rw [hit y, hit z, inv y z hyz]
  rintro ⟨f, mf, cf, hom⟩
  have read := recover (fun x => (f x).val) mf.subtype_val hom b univ
    MeasurableSet.univ (by simp) (by
      intro u
      have hu : {v : (Uᶜ : Set Y) | v.val = u}.Countable :=
        (countable_singleton u).preimage Subtype.val_injective
      have hc := hu.biUnion fun v _ => cf v
      apply (hc.preimage (actualFixedSection_injective false b)).mono
      rintro w ⟨_, hw⟩
      exact mem_iUnion₂.mpr ⟨f (physicalInterleaveTape b w), hw, rfl⟩)
  obtain ⟨w, i, hi⟩ := read.exists
  exact (f (physicalInterleaveTape b w)).property (mem_iUnion.mpr ⟨i, hi⟩)

/-- Corollary 10.7.4. The same invariant Borel conull restriction witnesses
both failures. No invariance or ergodicity assumption is made on ν. -/
theorem printed_thomas_10_7_4
    (F : Y → Y → Prop) (hF : Equivalence F)
    (mF : MeasurableSet {p : Y × Y | F p.1 p.2})
    (cF : ∀ y, {z | F y z}.Countable) :
    (∀ (ν : Measure Y) [IsProbabilityMeasure ν],
      ∃ D : Set Y, MeasurableSet D ∧ ν Dᶜ = 0 ∧
        (∀ y z, F y z → (y ∈ D ↔ z ∈ D)) ∧
        StandardBorelSpace D ∧ IsCBER (restriction F D) ∧
        (¬ ∃ f : Cantor → D, Measurable f ∧ (∀ u, {x | f x = u}.Countable) ∧
          ∀ x z, actualTapeDegreeSame x z → F (f x).val (f z).val) ∧
        ¬ WeaklyUniversal (restriction F D)) ∧
    ¬ StronglyUniversal F := by
  have weak (ν : Measure Y) [IsProbabilityMeasure ν] := no_weak_map F hF mF cF ν
  have turing : IsCBER actualTapeDegreeSame :=
    ⟨actualTapeDegreeSame_equivalence, actualTapeDegreeSame_borel, actualTapeDegreeSame_countable⟩
  constructor
  · intro ν hν
    obtain ⟨D, mD, nD, inv, no⟩ := weak ν
    exact ⟨D, mD, nD, inv, mD.standardBorel, IsCBER.restrict ⟨hF, mF, cF⟩ D,
      no, fun h => no (h actualTapeDegreeSame turing)⟩
  · rintro ⟨ν, hν, _, all⟩
    obtain ⟨D, mD, nD, _, no⟩ := weak ν
    exact no (Universal.weaklyUniversal (F := restriction F D)
      (all D mD ((prob_compl_eq_zero_iff mD).mp nD)) actualTapeDegreeSame turing)

end IU1074
