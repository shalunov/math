module

public import AnalyticQuotaStandard
public import Mathlib.Topology.GDelta.MetrizableSpace

@[expose] public section
open Function Filter MeasureTheory Set Topology
open scoped Topology

namespace InvariantsUniversality.InvariantChoice.Concentration1021

open InvariantsUniversality.Transport.AnalyticQuota
open InvariantsUniversality.HKLColoring

noncomputable section

variable {Z Y : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] [Nonempty Y]

/-- Globally compact graph: closed tests have compact projections, so
the authenticated compact Borel selector applies to the exact fibre.
The default point is used only on the complement of the true domain. -/
theorem compactGraph_borelSelectionOnProjection_1021
    (C : Set (Z × Y)) (hC : IsCompact C) :
    MeasurableSet (Prod.fst '' C) ∧
      ∃ s : Z → Y, Measurable s ∧ ∀ x ∈ Prod.fst '' C, (x,s x) ∈ C := by
  classical
  let P := Prod.fst '' C
  have hP : IsClosed P := (hC.image continuous_fst).isClosed
  let y₀ := Classical.choice (inferInstance : Nonempty Y)
  let F (x : Z) : Set Y := if x ∈ P then (fun y => (x,y)) ⁻¹' C else {y₀}
  have hAt (x : Z) (hx : x ∈ P) : F x = (fun y => (x,y)) ⁻¹' C := by
    simp [F, hx]
  have hOff (x : Z) (hx : x ∉ P) : F x = {y₀} := by
    simp [F, hx]
  have hFC (x : Z) : IsClosed (F x) := by
    by_cases hx : x ∈ P
    · rw [hAt x hx]
      exact hC.isClosed.preimage (continuous_const.prodMk continuous_id)
    · rw [hOff x hx]
      exact isClosed_singleton
  have hFN (x : Z) : (F x).Nonempty := by
    by_cases hx : x ∈ P
    · rw [hAt x hx]
      obtain ⟨⟨x',y⟩,hy,rfl⟩ := hx
      exact ⟨y,hy⟩
    · rw [hOff x hx]
      exact singleton_nonempty _
  let E : Setoid Z := ⟨Eq,⟨Eq.refl,Eq.symm,Eq.trans⟩⟩
  have hEg : IsClosed (graphOf E) := by
    change IsClosed {p : Z × Z | p.1 = p.2}
    exact isClosed_eq continuous_fst continuous_snd
  have hFI (x y : Z) (h : E.r x y) : F x = F y := congrArg F h
  have hMiss (D : Set Y) (hD : IsClosed D) : AnalyticSet {x | ¬ (F x ∩ D).Nonempty} := by
    let Q := Prod.fst '' (C ∩ Prod.snd ⁻¹' D)
    have hQ : IsClosed Q := ((hC.inter_right (hD.preimage continuous_snd)).image continuous_fst).isClosed
    have hHit (x : Z) : (((fun y => (x,y)) ⁻¹' C) ∩ D).Nonempty ↔ x ∈ Q := by
      constructor
      · rintro ⟨y,hy⟩
        exact ⟨(x,y),hy,rfl⟩
      · rintro ⟨⟨x',y⟩,hy,rfl⟩
        exact ⟨y,hy⟩
    have hSingleton : (({y₀} : Set Y) ∩ D).Nonempty ↔ y₀ ∈ D := by
      constructor
      · rintro ⟨y,hy,hDy⟩
        have hEq : y = y₀ := mem_singleton_iff.mp hy
        exact hEq ▸ hDy
      · exact fun h => ⟨y₀,mem_singleton _,h⟩
    have he : {x | (F x ∩ D).Nonempty} = (P ∩ Q) ∪ (Pᶜ ∩ {x | y₀ ∈ D}) := by
      ext x
      change (F x ∩ D).Nonempty ↔ x ∈ (P ∩ Q) ∪ (Pᶜ ∩ {x | y₀ ∈ D})
      by_cases hx : x ∈ P
      · rw [hAt x hx, hHit]
        simp [hx]
      · rw [hOff x hx,hSingleton]
        simp [hx]
    have hConst : MeasurableSet ({x : Z | y₀ ∈ D}) := by
      by_cases h : y₀ ∈ D
      · simpa only [h,Set.ofPred_true] using (MeasurableSet.univ : MeasurableSet (univ : Set Z))
      · simpa only [h,Set.ofPred_false] using (MeasurableSet.empty : MeasurableSet (∅ : Set Z))
    have heB : MeasurableSet {x | (F x ∩ D).Nonempty} := by
      rw [he]
      exact (hP.measurableSet.inter hQ.measurableSet).union
        (hP.measurableSet.compl.inter hConst)
    exact heB.compl.analyticSet
  obtain ⟨s,hs,_,hS⟩ := invariant_borel_compact_selector E hEg.measurableSet.analyticSet F hFC hFN
    hFI hMiss
  refine ⟨hP.measurableSet,s,hs,?_⟩
  intro x hx
  have h := hS x
  rw [hAt x hx] at h
  exact h

/-- For the actual globally Kσ Boolean cells, paste each compact
component's certified selection at the first index whose projection
contains the base point. -/
theorem countableCompactGraphUnion_borelSelection_1021
    (C : ℕ → Set (Z × Y)) (hC : ∀ n, IsCompact (C n)) :
    MeasurableSet (Prod.fst '' (⋃ n, C n)) ∧
      ∃ s : Z → Y, Measurable s ∧ ∀ x ∈ Prod.fst '' (⋃ n, C n), (x,s x) ∈ ⋃ n, C n := by
  classical
  let P (n : ℕ) := Prod.fst '' C n
  let U := ⋃ n, P n
  have hProj : Prod.fst '' (⋃ n, C n) = U := image_iUnion
  have hPick (n : ℕ) : MeasurableSet (P n) ∧
      ∃ s : Z → Y, Measurable s ∧ ∀ x ∈ P n, (x,s x) ∈ C n :=
    compactGraph_borelSelectionOnProjection_1021 (C n) (hC n)
  have hP (n : ℕ) : MeasurableSet (P n) := (hPick n).1
  choose s hs hsg using fun n => (hPick n).2
  have hU : MeasurableSet U := MeasurableSet.iUnion hP
  let R (n : ℕ) (x : Z) := x ∉ U ∨ x ∈ P n
  have hR (x : Z) : ∃ n, R n x := by
    by_cases hx : x ∈ U
    · obtain ⟨n,hn⟩ := mem_iUnion.mp hx
      exact ⟨n,Or.inr hn⟩
    · exact ⟨0,Or.inl hx⟩
  have hRm (n : ℕ) : MeasurableSet {x | R n x} := hU.compl.union (hP n)
  rw [hProj]
  refine ⟨hU,fun x => s (Nat.find (hR x)) x,Measurable.find hs hRm hR,?_⟩
  intro x hx
  exact mem_iUnion.mpr ⟨_,hsg _ x ((Nat.find_spec (hR x)).resolve_left (fun hn => hn hx))⟩

end

end InvariantsUniversality.InvariantChoice.Concentration1021
