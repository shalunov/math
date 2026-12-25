module

public import IU1143ChangingTheBaseFullLiftBandSaturation
import Mathlib.Tactic.Linarith

@[expose] public section

open MeasureTheory Set Function
open scoped ENNReal MeasureTheory

namespace InvariantsAndUniversality.MeasureGeometry.ChangingBase1143

open InvariantsAndUniversality.StatisticalExperiments
noncomputable section

variable {S B W Y I J : Type*} [MeasurableSpace S] [MeasurableSpace B]
  [MeasurableSpace W] [MeasurableSpace Y]
variable {G : I → Measure S} {H : J → Measure W} [∀ i, IsFiniteMeasure (G i)]
variable {p : S → B} {q : W → Y}
section LabelMap
variable (m : Measure B) (μ : Measure Y) (E : SourcePositiveL1 G ≃ SourcePositiveL1 H)
variable (hLift : ∀ u : SourcePositiveL1 G, (E u).1.map q = μ ↔ u.1.map p = m)
variable (hMap : ∀ i, (G i).map p = m)

/-- Send an original label to the physical full law determined by that row. -/
def physicalImageOfOldRow (i : I) : AllFullBandLifts H q μ :=
  let u : SourcePositiveL1 G := ⟨G i,inferInstance,CountablyGeneratedAC.generator G i⟩
  ⟨E u,(hLift u).mpr (hMap i)⟩

/-- Every physical law has an original row, even if a row has many labels. -/
theorem physicalImageOfOldRow_surjective (hFull : GeneratedCompleteLiftFamily G p m) :
    Surjective (physicalImageOfOldRow m μ E hLift hMap) := by
  intro v
  let u := E.symm v.1
  have hu : E u = v.1 := E.apply_symm_apply _
  have hum : u.1.map p = m := (hLift u).mp (by rw [hu]; exact v.2)
  let : IsFiniteMeasure u.1 := u.2.1
  obtain ⟨i,hi⟩ := hFull u.1 u.2.2 hum
  refine ⟨i,Subtype.ext ?_⟩
  exact (congrArg E (show (⟨G i,inferInstance,CountablyGeneratedAC.generator G i⟩ :
    SourcePositiveL1 G) = u from Subtype.ext hi)).trans hu

end LabelMap

private theorem physicalTV_eq_twice_overlap
    (x y : Measure S) [IsFiniteMeasure x] [IsFiniteMeasure y] (h : x univ = y univ) :
    ((x.toSignedMeasure - y.toSignedMeasure).totalVariation univ).toReal =
      2 * overlapDistance x y := by
  have e := congrArg ENNReal.toReal (finite_signed_diff_TV_add_meet x y)
  have hf := measure_ne_top (x ⊓ y) univ
  rw [ENNReal.toReal_add (measure_ne_top _ _) (ENNReal.add_ne_top.mpr ⟨hf,hf⟩),
    ENNReal.toReal_add hf hf,
    ENNReal.toReal_add (measure_ne_top x _) (measure_ne_top y _),← h] at e
  unfold overlapDistance
  linarith only [e]

/-- Each pair has equal masses on its own carrier. -/
theorem physicalOverlap_of_signedTV
    (a b : Measure S) (c d : Measure W)
    [IsFiniteMeasure a] [IsFiniteMeasure b] [IsFiniteMeasure c] [IsFiniteMeasure d]
    (hab : a univ = b univ) (hcd : c univ = d univ)
    (hTV : (c.toSignedMeasure - d.toSignedMeasure).totalVariation univ =
      (a.toSignedMeasure - b.toSignedMeasure).totalVariation univ) :
    overlapDistance c d = overlapDistance a b := by
  have e := congrArg ENNReal.toReal hTV
  rw [physicalTV_eq_twice_overlap c d hcd,physicalTV_eq_twice_overlap a b hab] at e
  linarith only [e]

section Physical
variable (hp : Measurable p) (hq : Measurable q)
variable (m : Measure B) (μ : Measure Y) (E : SourcePositiveL1 G ≃ SourcePositiveL1 H)
variable (hLift : ∀ u : SourcePositiveL1 G, (E u).1.map q = μ ↔ u.1.map p = m)
variable (hTV : ∀ u v : SourcePositiveL1 G,
  letI : IsFiniteMeasure u.1 := u.2.1
  letI : IsFiniteMeasure v.1 := v.2.1
  letI : IsFiniteMeasure (E u).1 := (E u).2.1
  letI : IsFiniteMeasure (E v).1 := (E v).2.1
  ((E u).1.toSignedMeasure - (E v).1.toSignedMeasure).totalVariation univ =
    (u.1.toSignedMeasure - v.1.toSignedMeasure).totalVariation univ)

variable (hMap : ∀ i, (G i).map p = m)

private theorem mass_of_marginal {x : Measure S} {b : Measure B}
    (hp : Measurable p) (h : x.map p = b) : x univ = b univ := by
  rw [← h,Measure.map_apply hp MeasurableSet.univ,preimage_univ]

include hp hq hLift hTV hMap
theorem physicalImageOfOldRow_overlap (i j : I) :
    let e := physicalImageOfOldRow m μ E hLift hMap
    let T := allFullBandLiftLaw H q μ
    overlapDistance (T (e i)) (T (e j)) = overlapDistance (G i) (G j) := by
  let u (i : I) : SourcePositiveL1 G := ⟨G i,inferInstance,CountablyGeneratedAC.generator G i⟩
  let e := physicalImageOfOldRow m μ E hLift hMap
  let T := allFullBandLiftLaw H q μ
  have h (i : I) : (T (e i)).map q = μ := (e i).2
  exact physicalOverlap_of_signedTV (G i) (G j) (T (e i)) (T (e j))
    ((mass_of_marginal hp (hMap i)).trans (mass_of_marginal hp (hMap j)).symm)
    ((mass_of_marginal hq (h i)).trans (mass_of_marginal hq (h j)).symm)
    (hTV (u i) (u j))

theorem physicalFullLiftRows_branching
    (hm : m univ = μ univ) (hs : SingularRowsOnCuts (measurablePullbackBase hp) G) :
    SingularRowsOnCuts (measurablePullbackBase hq) (allFullBandLiftLaw H q μ) := by
  obtain ⟨i,j,hij⟩ := hs univ (@MeasurableSet.univ S (measurablePullbackBase hp).sigma)
  have hsij : G i ⟂ₘ G j := by simpa only [Measure.restrict_univ] using hij
  have h0 : G i ⊓ G j = 0 := (Measure.mutuallySingular_iff_disjoint.mp hsij).eq_bot
  let e := physicalImageOfOldRow m μ E hLift hMap
  let T := allFullBandLiftLaw H q μ
  have h : overlapDistance (T (e i)) (T (e j)) = overlapDistance (G i) (G j) :=
    physicalImageOfOldRow_overlap hp hq m μ E hLift hTV hMap i j
  have hmass : T (e i) univ = G i univ :=
    (mass_of_marginal hq (show (T (e i)).map q = μ from (e i).2)).trans
      (hm.symm.trans (mass_of_marginal hp (hMap i)).symm)
  unfold overlapDistance at h
  rw [hmass,h0,show (0 : Measure S) univ = 0 from rfl,ENNReal.toReal_zero] at h
  have hmeet : T (e i) ⊓ T (e j) = 0 := by
    apply Measure.measure_univ_eq_zero.mp
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.zero_ne_top).mp
    rw [ENNReal.toReal_zero]
    linarith only [h]
  have hsing : T (e i) ⟂ₘ T (e j) :=
    Measure.mutuallySingular_iff_disjoint.mpr (disjoint_iff.mpr hmeet)
  exact fun _ _ => ⟨e i,e j,hsing.mono Measure.restrict_le_self Measure.restrict_le_self⟩

end Physical

/-- A choice of representatives suffices for an unmarked embedding. -/
theorem unmarkedIsometricMap_iff_of_surjective_law_charts
    {A B C D : Type*} (e : A → C) (f : B → D) (he : Surjective e) (hf : Surjective f)
    (dA : A → A → ℝ) (dB : B → B → ℝ) (dC : C → C → ℝ) (dD : D → D → ℝ)
    (hA : ∀ i j,dC (e i) (e j) = dA i j) (hB : ∀ i j,dD (f i) (f j) = dB i j) :
    (∃ T : A → B,∀ i j,dB (T i) (T j) = dA i j) ↔
    (∃ U : C → D,∀ i j,dD (U i) (U j) = dC i j) := by
  constructor
  · rintro ⟨T,hT⟩
    choose s hs using he
    refine ⟨fun i => f (T (s i)),fun i j => ?_⟩
    rw [hB,hT,← hA,hs,hs]
  · rintro ⟨U,hU⟩
    choose t ht using hf
    refine ⟨fun i => t (U (e i)),fun i j => ?_⟩
    rw [← hB,ht,ht,hU,hA]

#print axioms physicalImageOfOldRow_surjective
#print axioms physicalImageOfOldRow_overlap
#print axioms physicalFullLiftRows_branching
#print axioms unmarkedIsometricMap_iff_of_surjective_law_charts
end
end InvariantsAndUniversality.MeasureGeometry.ChangingBase1143
