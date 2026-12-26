module

public import IU1021OriginalSignedBandToPublicQuotientSchedule
public import IU1021OriginalSignedBandActualRNCellAvailability
public import IU1021CountableOriginalCarrierFamilyEssentialUnion

@[expose] public section
open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory Topology

namespace InvariantsUniversality.InvariantChoice.Concentration1021

open InvariantsUniversality.Transport.SimultaneousImprovement
open ProbabilityTheory

noncomputable section

variable {Z Y : Type*} [MeasurableSpace Z] [MeasurableSpace Y]

/-- The public positive weights give a single actual fixed-marginal
signed-band lift, absolutely continuous above every supplied constituent. -/
theorem originalSignedFixedMarginal_exists_dominatingMixture_1021
    (H : Submodule ℝ (SignedMeasure (Z × Y))) (hi : PositiveIdealPart1021 H)
    (hc : SignedTVClosed1021 H) (μ : Measure Z) [IsProbabilityMeasure μ]
    (q : ℕ → Measure (Z × Y))
    (hq : ∀ n, q n ∈ originalSignedFixedMarginalFamily1021 H μ) :
    ∃ T ∈ originalSignedFixedMarginalFamily1021 H μ, ∀ n, q n ≪ T := by
  let B := signedBandPositiveNormClosedIdeal1021 H hi hc
  let k (n : ℕ) : Kernel PUnit (Z × Y) := Kernel.const PUnit (q n)
  let T := positiveMixture k ()
  have hTfst : T.fst = μ := by
    apply positiveMixture_fst k () μ
    intro n
    simpa only [k,Kernel.const_apply] using (hq n).1
  let _ : IsProbabilityMeasure T := ⟨by rw [← Measure.fst_univ,hTfst,measure_univ]⟩
  let m (n : ℕ) := positiveMixWeight n • q n
  have hTsum : T = Measure.sum m := by
    simpa only [T,m,k,Kernel.const_apply] using positiveMixture_at k ()
  let hFinSum : IsFiniteMeasure (Measure.sum m) := by rw [← hTsum]; infer_instance
  let _ : IsFiniteMeasure (Measure.sum m) := hFinSum
  have hTmem : T ∈ B.laws := by
    rw [hTsum]
    apply B.mem_of_countable_sum m _ hFinSum
    intro n
    obtain ⟨hn,_⟩ := (hq n).2
    have hmFin : IsFiniteMeasure (m n) :=
      isFiniteMeasure_of_le (Measure.sum m) (Measure.le_sum m n)
    exact B.mem_of_ac (q n) (hq n).2 hn (m n) hmFin
      Measure.smul_absolutelyContinuous
  refine ⟨T,⟨hTfst,hTmem⟩,fun n => ?_⟩
  simpa only [T,k,Kernel.const_apply] using positiveMixture_absolutelyContinuous k () n

/-- One lift from the original F already realizes the exact essential
union of carrier sets on the given cell. Equivalence of all null covers
determines the carrier modulo the fixed base measure, so this can be
used with arbitrary compatible representatives. -/
theorem originalSignedFixedMarginal_cellCarrier_attained_1021
    (H : Submodule ℝ (SignedMeasure (Z × Y))) (hi : PositiveIdealPart1021 H)
    (hc : SignedTVClosed1021 H) (μ : Measure Z) [IsProbabilityMeasure μ]
    (hNonempty : (originalSignedFixedMarginalFamily1021 H μ).Nonempty)
    (C : Set (Z × Y)) :
    ∃ T ∈ originalSignedFixedMarginalFamily1021 H μ,
      ∀ A : Set Z, (T.restrict C).fst Aᶜ = 0 ↔
        ∀ π ∈ originalSignedFixedMarginalFamily1021 H μ, (π.restrict C).fst Aᶜ = 0 := by
  let F := originalSignedFixedMarginalFamily1021 H μ
  let _ : Nonempty F := hNonempty.to_subtype
  let baseCell (q : F) := (q.val.restrict C).fst
  let D (q : F) := {z | 0 < (baseCell q).rnDeriv μ z}
  have hD (q : F) : MeasurableSet (D q) :=
    measurableSet_lt measurable_const (Measure.measurable_rnDeriv _ _)
  have hAC (q : F) : baseCell q ≪ μ := by
    have hMap : q.val.fst = μ := q.property.1
    rw [← hMap]
    exact (Measure.absolutelyContinuous_restrict (μ := q.val) (s := C)).map measurable_fst
  have hDNull (q : F) (A : Set Z) : baseCell q Aᶜ = 0 ↔ μ (D q \ A) = 0 := by
    obtain ⟨hQ,_⟩ := q.property.2
    let _ : IsFiniteMeasure q.val := hQ
    let _ : IsFiniteMeasure (baseCell q) := Measure.isFiniteMeasure_map (q.val.restrict C) Prod.fst
    have hSet : {z | 0 < (baseCell q).rnDeriv μ z ∧ z ∉ A} = D q \ A := by
      ext z
      simp [D]
    simpa only [ae_iff,not_imp,hSet] using
      (rnPositiveCarrier_ae_subsets_iff_null_map_1021 (baseCell q) μ (hAC q) A).symm
  obtain ⟨v,hV,_⟩ := countable_originalCarrierFamily_essentialUnion_1021 μ D hD
  obtain ⟨T,hT,hMajor⟩ := originalSignedFixedMarginal_exists_dominatingMixture_1021
    H hi hc μ (fun n => (v n).val) (fun n => (v n).property)
  refine ⟨T,hT,fun A => ?_⟩
  constructor
  · intro hTA π hπ
    let q : F := ⟨π,hπ⟩
    have hSelected (n : ℕ) : μ (D (v n) \ A) = 0 := by
      apply (hDNull (v n) A).mp
      exact ((hMajor n).restrict C).map measurable_fst hTA
    have hAll : μ ((⋃ n, D (v n)) \ A) = 0 := by
      rw [iUnion_sdiff]
      exact measure_iUnion_null_iff.mpr hSelected
    apply (hDNull q A).mpr
    have hIncl : D q \ A ⊆ (D q \ (⋃ n, D (v n))) ∪ ((⋃ n, D (v n)) \ A) := by
      intro z hz
      by_cases h : z ∈ ⋃ n, D (v n)
      · exact Or.inr ⟨h,hz.2⟩
      · exact Or.inl ⟨hz.1,h⟩
    exact measure_mono_null hIncl (measure_union_null (hV q) hAll)
  · intro h
    exact h T hT

end

end InvariantsUniversality.InvariantChoice.Concentration1021
