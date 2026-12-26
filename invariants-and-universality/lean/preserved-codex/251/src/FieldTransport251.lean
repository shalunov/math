import CellEquivalence251

/-! Least-Supports 1239–1251. The external result is expressed with
unbundled small-set predicates. This module does not import or assert it. -/
open Function Set MeasureTheory

namespace LS.IdealPrime.Transport251

def ProperSigma {Y : Type} (I : Set Y → Prop) : Prop :=
  I ∅ ∧ (∀ ⦃s t⦄, s ⊆ t → I t → I s) ∧
  (∀ s : ℕ → Set Y, (∀ n, I (s n)) → I (⋃ n, s n)) ∧ ¬ I univ

def BorelCCC {Y : Type} [MeasurableSpace Y] (I : Set Y → Prop) : Prop :=
  ∀ S : Set (Set Y), (∀ a ∈ S, MeasurableSet a ∧ ¬ I a) →
    S.Pairwise (fun a b => I (a ∩ b)) → S.Countable

/-- The mathematical telescope of §2.5.4 on Boolean cells.
The index type will be a singleton or ℕ. -/
def CellTheorem (L : Type) : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (I : CellBase L → Set Y → Prop),
    (∀ x, ProperSigma (I x)) →
    (∀ x x', sameP x x' → I x = I x') →
    (∀ x, BorelCCC (I x)) →
    (∀ (D : Type) [MeasurableSpace D] [StandardBorelSpace D]
      (A : Set (CellBase L × D × Y)), MeasurableSet A →
        MeasurableSet {p : CellBase L × D | ¬ I p.1 {y | (p.1,p.2,y) ∈ A}}) →
    ∀ R : Set (CellBase L × Y), AnalyticSet R →
      (∀ x, ¬ I x {y | (x,y) ∈ R}) →
      ∃ r : CellBase L → CellBase L, Continuous r ∧ Injective r ∧
        (∀ x x' c, r x c = r x' c ↔ x c = x' c) ∧ ∃ y, ∀ x, (r x,y) ∈ R

variable {J L Y : Type} (e : J ≃ L) (K : X J → SmallIdeal Y) (R : Set (X J × Y))

def smallAt (x : CellBase L) : Set Y → Prop := (K ((code e).symm x)).small

def relAt : Set (CellBase L × Y) :=
  (fun p => ((code e).symm p.1,p.2)) ⁻¹' R

theorem properAt (x : CellBase L) : ProperSigma (smallAt e K x) := by
  let I := K ((code e).symm x)
  exact ⟨I.empty, fun _ _ h => I.mono h, I.union, I.proper⟩

variable [TopologicalSpace Y] [MeasurableSpace Y] {K R}

theorem invariantAt (h : FieldInput.{0,0} K R) (x x' : CellBase L) (hx : sameP x x') :
    smallAt e K x = smallAt e K x' :=
  congrArg SmallIdeal.small (h.invariant _ _ ((decode_P e _ _).mpr hx))

theorem cccAt (h : FieldInput.{0,0} K R) (x : CellBase L) : BorelCCC (smallAt e K x) :=
  h.ccc ((code e).symm x)

theorem positiveAt (h : FieldInput.{0,0} K R) (x : CellBase L) :
    ¬ smallAt e K x {y | (x,y) ∈ relAt e R} :=
  h.positive ((code e).symm x)

theorem testsAt [Countable J] [Countable L] (h : FieldInput.{0,0} K R)
    (D : Type) [MeasurableSpace D] [StandardBorelSpace D]
    (A : Set (CellBase L × D × Y)) (hA : MeasurableSet A) :
    MeasurableSet {p : CellBase L × D | ¬ smallAt e K p.1 {y | (p.1,p.2,y) ∈ A}} := by
  have hB := h.tests D ((fun p => (code e p.1,p.2)) ⁻¹' A)
    (hA.preimage (((measurable_code e).1.comp measurable_fst).prodMk measurable_snd))
  have hq : Measurable (fun p : CellBase L × D => ((code e).symm p.1,p.2)) :=
    ((measurable_code e).2.comp measurable_fst).prodMk measurable_snd
  simpa only [preimage_ofPred_eq, mem_preimage, Homeomorph.apply_symm_apply, smallAt]
    using hB.preimage hq

theorem analyticAt [Countable L] [PolishSpace Y] (h : FieldInput.{0,0} K R) :
    AnalyticSet (relAt e R) := by
  let : MetricSpace (CellBase L) := TopologicalSpace.metrizableSpaceMetric _
  have : PolishSpace (CellBase L) := by infer_instance
  exact h.analytic.preimage (((code e).symm.continuous.comp continuous_fst).prodMk continuous_snd)

/-- Use the same target point and the conjugate of the supplied injection. -/
theorem transport (e : J ≃ L) [Countable J] [Countable L] (supplier : CellTheorem L) :
    IdealField.{0,0} J := by
  intro Z _ _ _ _ I A h
  obtain ⟨r,hr,hi,hc,y,hy⟩ := supplier (smallAt e I) (properAt e I)
    (invariantAt e h) (cccAt e h) (testsAt e h) (relAt e A) (analyticAt e h) (positiveAt e h)
  obtain ⟨hg,hgi,hgc⟩ := conjugate e r hr hi hc
  exact ⟨(code e).symm ∘ r ∘ code e,hg,hgi,hgc,y,fun x => hy (code e x)⟩

end LS.IdealPrime.Transport251
