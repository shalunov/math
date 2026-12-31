import Lipecki2013.Cardinality
noncomputable section
open Set Filter MeasureTheory Function Topology InvariantsAndUniversality.MeasureGeometry
open scoped ENNReal NNReal
namespace Lipecki2013
set_option maxHeartbeats 340000
variable {Ω : Type*}

open Lipecki2015
variable {m n : MeasurableSpace Ω}
variable {μ : @Measure Ω m} [@IsFiniteMeasure Ω m μ] {U : Set Ω}

open scoped Cardinal

theorem Separated.singular {r : MeasurableSpace Ω} {d e : Charge r}
    (h : Separated d e) : Lipecki2015.law d ⟂ₘ Lipecki2015.law e := by
  obtain ⟨A,ha,hb⟩ := h
  let R := rawSigmaAlgebra r
  refine ⟨rawStoneHat R A,(rawStoneHat_isClopen R A).isClosed.measurableSet,?_,?_⟩
  · exact (law_hat d A).trans ha
  · rw [← rawStoneHat_compl]
    exact (law_hat e (flip A)).trans hb

theorem Separated.orthogonal {r : MeasurableSpace Ω} {d e f : Charge r}
    (h : Separated d e) (a : ∀ E, f.value E ≤ d.value E)
    (b : ∀ E, f.value E ≤ e.value E) (E : Event r) : f.value E = 0 := by
  obtain ⟨A,ha,hb⟩ := h
  rw [value_split f A E,vanish f (nonpos_iff_eq_zero.mp ((a A).trans_eq ha)),
    vanish f (nonpos_iff_eq_zero.mp ((b (flip A)).trans_eq hb)),zero_add]

/-- Exact size of a subfamily. Larger extreme sets need not have this cardinal. -/
theorem maximal_singular_family {P : ℕ → RawOutputFinitePartition n}
    (cof : RawHullRankCofinal (m := m) μ P) (pos : 0 < μ (patch μ P)) :
    ∃ S : Set (Extensions μ n), #S = 2 ^ 𝔠 ∧
      (∀ x ∈ S, Extreme x ∧ ¬ IsCA x ∧ pureMass x = μ (patch μ P)) ∧
      S.Pairwise (fun x y => Separated (part x.raw) (part y.raw)) ∧
      S.Pairwise (fun x y => Lipecki2015.law (part x.raw) ⟂ₘ Lipecki2015.law (part y.raw)) := by
  obtain ⟨x,e,sep⟩ := pairwise_extremes cof pos
  have pw : (range x).Pairwise (fun x y => Separated (part x.raw) (part y.raw)) := by
    rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ ne
    exact sep (mt (congrArg x) ne)
  refine ⟨range x,?_,?_,pw,fun _ hx _ hy ne => (pw hx hy ne).singular⟩
  · have k := Cardinal.mk_range_eq_of_injective x.injective
    simpa only [card_tag,Cardinal.lift_two_power,Cardinal.lift_continuum,
      Cardinal.lift_id',Cardinal.lift_id] using k
  · rintro _ ⟨s,rfl⟩
    exact e s

/-- The two maxima and the pairwise singularity assertion for the actual sigma-join. -/
theorem pure_mass_and_singularity (μ : @Measure Ω m) [@IsFiniteMeasure Ω m μ]
    (n : MeasurableSpace Ω) :
    ∃ P : ℕ → RawOutputFinitePartition n, RawHullRankCofinal (m := m) μ P ∧
      let U := patch μ P
      RawMS m U ∧
      IsGreatest (Set.range (pureMass (μ := μ) (n := n))) (μ U) ∧
      IsGreatest (pureMass '' {x : Extensions μ n | Extreme x}) (μ U) ∧
      ((∀ x : Extensions μ n, IsCA x) ↔ μ U = 0) ∧
      (0 < μ U → ∃ S : Set (Extensions μ n), #S = 2 ^ 𝔠 ∧
        (∀ x ∈ S, Extreme x ∧ ¬ IsCA x ∧ pureMass x = μ U) ∧
        S.Pairwise (fun x y => Separated (part x.raw) (part y.raw))) := by
  obtain ⟨P,cof,h,_⟩ := exists_rawHullInfinitePatch_full_sequence (m := m) (n := n) μ
  refine ⟨P,cof,h,(maxima cof).1,(maxima cof).2,allCA_iff_null cof,fun pos => ?_⟩
  obtain ⟨S,size,e,sep,_⟩ := maximal_singular_family cof pos
  exact ⟨S,size,e,sep⟩

end Lipecki2013
