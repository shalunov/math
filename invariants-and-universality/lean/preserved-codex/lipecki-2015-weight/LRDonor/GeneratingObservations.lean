module

public import LRDonor.Concentration
public import Mathlib.MeasureTheory.SetAlgebra
import Mathlib.MeasureTheory.Measure.Trim
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal BigOperators symmDiff
namespace InvariantsAndUniversality.MeasureGeometry

variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
set_option maxHeartbeats 600000

/-- A test patch sees rank at least n on a positive subpatch. Its
witnesses need not be a covering partition: the unused complement
can always be appended to the finite list. -/
def RankObservedOn (P : Y → Measure S) (p : S → X) (μ : Measure X)
    (A : Set (Set S)) (B : Set X) (n : ℕ) : Prop :=
  ∃ D ⊆ B, MeasurableSet D ∧ 0 < μ D ∧
    ∃ C : Fin n → Set S, (∀ i, C i ∈ A) ∧ Pairwise (Function.onFun Disjoint C) ∧
      ∀ i, ∃ ρ, PartialAvailableRow P p μ D ρ ∧ ρ (C i)ᶜ = 0

theorem RankObservedOn.mono {P : Y → Measure S} {p : S → X} {μ : Measure X}
    {A A' : Set (Set S)} {B : Set X} {n : ℕ} (h : RankObservedOn P p μ A B n)
    (hle : A ⊆ A') : RankObservedOn P p μ A' B n := by
  obtain ⟨D,hD,hmD,hpos,C,hC,hdis,hrow⟩ := h
  exact ⟨D,hD,hmD,hpos,C,fun i => hle (hC i),hdis,hrow⟩

/-- Concentration identifies the physical rank witness with the finite
intersection of ordinary conditional-availability sets. -/
theorem rankObservedOn_iff_activeIntersection
    (P : Y → Measure S) [∀ y, IsFiniteMeasure (P y)] [Nonempty Y]
    {p : S → X} (hp : Measurable p) (μ : Measure X) [IsFiniteMeasure μ]
    (hP : ∀ y, (P y).map p = μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    {A : Set (Set S)} (hAm : ∀ C ∈ A, MeasurableSet C)
    {B : Set X} (hB : MeasurableSet B) (n : ℕ) :
    RankObservedOn P p μ A B n ↔
      ∃ C : Fin n → Set S, (∀ i, C i ∈ A) ∧ Pairwise (Function.onFun Disjoint C) ∧
      ∃ V : Fin n → Set X, (∀ i, ConditionalAvailability P p μ (C i) (V i)) ∧
        0 < μ (B ∩ ⋂ i, V i) := by
  classical
  constructor
  · rintro ⟨D,hDB,hD,hDpos,C,hC,hdis,hrow⟩
    choose V hV using fun i => conditionalAvailability_exists P hp μ hP (hAm _ (hC i))
    refine ⟨C,hC,hdis,V,hV,?_⟩
    have hmiss (i : Fin n) : μ (D \ V i) = 0 := by
      obtain ⟨r,hr,hz⟩ := hrow i
      have hrs := supported_by_base_restriction hp hD hr.2
      have hg := hr.1.restrict_family (hp hD)
      rw [hrs] at hg
      let : IsFiniteMeasure r := measure_solidHull_finite hp
        (hr.2.le.trans Measure.restrict_le_self)
      obtain ⟨y,hy⟩ := generatedComplete_restrictBase P hp μ hP hFull hD r hg hr.2
      have hql : r ≤ P y := hy.symm.trans_le Measure.restrict_le_self
      have hs : r.restrict (C i) = r := Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hz)
      have hdom : μ.restrict D ≤ μ.restrict (V i) := calc
        μ.restrict D = r.map p := hr.2.symm
        _ = (r.restrict (C i)).map p := congrArg (Measure.map p) hs.symm
        _ ≤ ((P y).restrict (C i)).map p :=
          Measure.map_mono (Measure.restrict_mono_measure hql _) hp
        _ ≤ μ.restrict (V i) := (hV i).upper y
      have hv := hdom (V i)ᶜ
      rw [Measure.restrict_apply (hV i).measurable.compl,
        Measure.restrict_apply (hV i).measurable.compl,compl_inter_self,measure_empty,inter_comm] at hv
      exact nonpos_iff_eq_zero.mp hv
    have hnull : μ (⋃ i, D \ V i) = 0 := measure_iUnion_null hmiss
    by_contra hn
    have hz : μ (B ∩ ⋂ i, V i) = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt hn)
    have hsub : D ⊆ (B ∩ ⋂ i, V i) ∪ ⋃ i, D \ V i := by
      intro x hx
      by_cases hv : ∀ i, x ∈ V i
      · exact Or.inl ⟨hDB hx,mem_iInter.mpr hv⟩
      · obtain ⟨i,hi⟩ := not_forall.mp hv
        exact Or.inr (mem_iUnion.mpr ⟨i,hx,hi⟩)
    exact hDpos.ne' (measure_mono_null hsub (measure_union_null hz hnull))
  · rintro ⟨C,hC,hdis,V,hV,hpos⟩
    let E := B ∩ ⋂ i, V i
    have hE : MeasurableSet E := hB.inter (MeasurableSet.iInter (fun i => (hV i).measurable))
    refine ⟨E,inter_subset_left,hE,hpos,C,hC,hdis,fun i => ?_⟩
    obtain ⟨r,hr,hz⟩ := (hV i).realize
    let ρ := r.restrict (p ⁻¹' E)
    have hmap : ρ.map p = μ.restrict E := by
      change (r.restrict (p ⁻¹' E)).map p = _
      rw [← Measure.restrict_map hp hE,hr.2,Measure.restrict_restrict hE,
        inter_eq_left.mpr (fun x hx => mem_iInter.mp hx.2 i)]
    exact ⟨ρ,⟨hr.1.mono Measure.restrict_le_self,hmap⟩,
      ((Measure.restrict_le_self (μ := r)).absolutelyContinuous hz)⟩

/-- An actual representative of the nth essential rank level. It is
tested on all measurable base patches, rather than at chosen points. -/
def ObservationRankLevel (P : Y → Measure S) (p : S → X) (μ : Measure X)
    (A : Set (Set S)) (n : ℕ) (R : Set X) : Prop :=
  MeasurableSet R ∧ ∀ B : Set X, MeasurableSet B →
    (0 < μ (B ∩ R) ↔ RankObservedOn P p μ A B n)

theorem observationRankLevel_exists
    (P : Y → Measure S) [∀ y, IsFiniteMeasure (P y)] [Nonempty Y]
    {p : S → X} (hp : Measurable p) (μ : Measure X) [IsFiniteMeasure μ]
    (hP : ∀ y, (P y).map p = μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    {A : Set (Set S)} (hAm : ∀ C ∈ A, MeasurableSet C) (n : ℕ) :
    ∃ R, ObservationRankLevel P p μ A n R := by
  classical
  let I := {i : (Fin n → Set S) × (Fin n → Set X) //
    (∀ j, i.1 j ∈ A) ∧ Pairwise (Function.onFun Disjoint i.1) ∧
    ∀ j, ConditionalAvailability P p μ (i.1 j) (i.2 j)}
  let V (i : I) := ⋂ j, i.1.2 j
  have hV (i : I) : MeasurableSet (V i) := MeasurableSet.iInter (fun j => (i.2.2.2 j).measurable)
  obtain ⟨J,hJ,hcov⟩ := finiteMeasure_countable_essential_cover μ V hV
  let : Countable J := hJ.to_subtype
  let R := ⋃ j : J, V j.1
  have hR : MeasurableSet R := MeasurableSet.iUnion (fun j => hV j.1)
  refine ⟨R,hR,fun B hB => ?_⟩
  rw [rankObservedOn_iff_activeIntersection P hp μ hP hFull hAm hB n]
  have reduced : (∃ i : I, 0 < μ (B ∩ V i)) ↔
      ∃ C : Fin n → Set S, (∀ i, C i ∈ A) ∧ Pairwise (Function.onFun Disjoint C) ∧
      ∃ V : Fin n → Set X, (∀ i, ConditionalAvailability P p μ (C i) (V i)) ∧
        0 < μ (B ∩ ⋂ i, V i) := by
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨i.1.1,i.2.1,i.2.2.1,i.1.2,i.2.2.2,hi⟩
    · rintro ⟨C,hC,hcd,W,hW,hw⟩
      exact ⟨⟨(C,W),hC,hcd,hW⟩,hw⟩
  rw [← reduced]
  constructor
  · intro h
    have he : ∃ j : J, 0 < μ (B ∩ V j.1) := by
      by_contra hn
      have hz (j : J) : μ (B ∩ V j.1) = 0 :=
        nonpos_iff_eq_zero.mp (le_of_not_gt (fun hj => hn ⟨j,hj⟩))
      have hz' : μ (B ∩ R) = 0 := by
        change μ (B ∩ ⋃ j : J, V j.1) = 0
        rw [inter_iUnion]
        exact measure_iUnion_null hz
      exact h.ne' hz'
    obtain ⟨j,hj⟩ := he
    exact ⟨j.1,hj⟩
  · rintro ⟨i,hi⟩
    by_contra hn
    have hz : μ (B ∩ R) = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt hn)
    have hsub : B ∩ V i ⊆ (B ∩ R) ∪ (V i \ R) := by
      intro x hx
      by_cases he : x ∈ R
      · exact Or.inl ⟨hx.1,he⟩
      · exact Or.inr ⟨hx.2,he⟩
    exact hi.ne' (measure_mono_null hsub (measure_union_null hz (hcov i)))

end InvariantsAndUniversality.MeasureGeometry
