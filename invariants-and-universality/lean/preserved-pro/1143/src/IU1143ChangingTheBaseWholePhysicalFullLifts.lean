module

public import IU1143ChangingTheBasePrincipalChart
public import IU1143ChangingTheBasePhysicalDisjointUnionReadback

public import IU1143ChangingTheBaseFullLiftBandSaturation

@[expose] public section

open MeasureTheory Set Function Filter
open scoped ENNReal MeasureTheory

namespace InvariantsAndUniversality.MeasureGeometry.ChangingBase1143

open InvariantsAndUniversality.StatisticalExperiments
noncomputable section

variable {S B Q I J : Type*}
variable [MeasurableSpace S] [MeasurableSpace B] [MeasurableSpace Q]
variable {V W : J → Type*} [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSpace (W i)]
variable {G : I → Measure S} (a : ∀ j,Measure (V j)) (b : ∀ j,Measure (W j))
local instance : MeasurableSpace (Σ j,W j) := SumBandSigma W

variable (E : ∀ j,ActualPrincipalCone (a j) ≃ ActualPrincipalCone (b j))
variable (hMass : ∀ j u,(E j u).1 univ = u.1 univ)

theorem coordinateLaw_finite (u : CoordinatePositiveL1 a) (j : J) :
    IsFiniteMeasure (u.1 j) := by
  refine ⟨lt_top_iff_ne_top.mpr (ne_top_of_le_ne_top u.2.2 ?_)⟩
  exact ENNReal.le_tsum (f := fun k => u.1 k univ) j

def positiveCoordinateSlot (u : CoordinatePositiveL1 a) (j : J) : ActualPrincipalCone (a j) :=
  ⟨u.1 j,coordinateLaw_finite a u j,u.2.1 j⟩

include hMass in
theorem carrierInverse_mass (j : J) (u : ActualPrincipalCone (b j)) :
    ((E j).symm u).1 univ = u.1 univ := by
  simpa only [Equiv.apply_symm_apply] using (hMass j ((E j).symm u)).symm

/-- Take every actual coordinate map and inverse on the entire
positive ℓ¹ sum. Total mass, not a countability convention on the
index type, verifies that forward and inverse still lie in ℓ¹. -/
def actualCoordinateConeEquiv (hMass : ∀ j u,(E j u).1 univ = u.1 univ) : CoordinatePositiveL1 a ≃ CoordinatePositiveL1 b where
  toFun u :=
    ⟨fun j => (E j (positiveCoordinateSlot a u j)).1,
      fun j => (E j (positiveCoordinateSlot a u j)).2.2,by
      change (∑' j,(E j (positiveCoordinateSlot a u j)).1 univ) ≠ ∞
      have e : (∑' j,(E j (positiveCoordinateSlot a u j)).1 univ) = ∑' j, u.1 j univ :=
        tsum_congr fun j => hMass j (positiveCoordinateSlot a u j)
      exact fun h => u.2.2 (e.symm.trans h)⟩
  invFun u :=
    ⟨fun j => ((E j).symm (positiveCoordinateSlot b u j)).1,
      fun j => ((E j).symm (positiveCoordinateSlot b u j)).2.2,by
      change (∑' j,((E j).symm (positiveCoordinateSlot b u j)).1 univ) ≠ ∞
      have e : (∑' j,((E j).symm (positiveCoordinateSlot b u j)).1 univ) = ∑' j, u.1 j univ :=
        tsum_congr fun j => carrierInverse_mass a b E hMass j (positiveCoordinateSlot b u j)
      exact fun h => u.2.2 (e.symm.trans h)⟩
  left_inv u := by
    apply Subtype.ext
    funext j
    exact congrArg Subtype.val ((E j).symm_apply_apply (positiveCoordinateSlot a u j))
  right_inv u := by
    apply Subtype.ext
    funext j
    exact congrArg Subtype.val ((E j).apply_symm_apply (positiveCoordinateSlot b u j))

variable {p : S → B} {q : ∀ j,V j → B}
variable (L : MarkedPositiveCoordinates G a p q)

/-- A whole physical carrier chart, rather than a map that may miss
lifts or drop branches. It is onto the entire generated band of
the actual physical disjoint sum. -/
def actualWholePhysicalCarrier (hMass : ∀ j u,(E j u).1 univ = u.1 univ) (L : MarkedPositiveCoordinates G a p q) :
    SourcePositiveL1 G ≃ SourcePositiveL1 (sumBandReferences b) :=
  L.equiv.trans ((actualCoordinateConeEquiv a b E hMass).trans (sumBandLawEquiv b))

/-- The original marked push at every old measurable base event is
the physical marked push at the corresponding Stone clopen. Only
actual measurable cuts are used in this passage. -/
theorem actualWholePhysicalCarrier_marked_cut
    (k : ∀ j,W j → Q) (hk : ∀ j,Measurable (k j))
    (C : Set B) (hC : MeasurableSet C) (D : Set Q) (hD : MeasurableSet D)
    (hPiece : ∀ j (u : ActualPrincipalCone (a j)),
      (E j u).1 (k j ⁻¹' D) = u.1 (q j ⁻¹' C))
    (u : SourcePositiveL1 G) :
    ((actualWholePhysicalCarrier a b E hMass L u).1.map (sumBandProjection k)) D =
      (u.1.map p) C := by
  change ((sumBandLaw b (actualCoordinateConeEquiv a b E hMass (L.equiv u))).map
    (sumBandProjection k)) D = _
  rw [sumBandLaw_map _ _ k hk, ← L.marked u,
    Measure.sum_apply _ hD,Measure.sum_apply _ hC]
  apply tsum_congr
  intro j
  rw [Measure.map_apply (hk j) hD,Measure.map_apply (L.target_measurable j) hC]
  exact hPiece j (positiveCoordinateSlot a (L.equiv u) j)

#print axioms actualWholePhysicalCarrier
#print axioms actualWholePhysicalCarrier_marked_cut
end
end InvariantsAndUniversality.MeasureGeometry.ChangingBase1143



open MeasureTheory Set Function Filter
open scoped ENNReal MeasureTheory

namespace InvariantsAndUniversality.MeasureGeometry.ChangingBase1143

open InvariantsAndUniversality.StatisticalExperiments
noncomputable section

variable {S B I J : Type*}
variable [MeasurableSpace S] [MeasurableSpace B]
variable {V W : J → Type*} [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSpace (W i)]
variable {G : I → Measure S} [∀ i,IsFiniteMeasure (G i)]
variable (a : ∀ j,Measure (V j)) (b : ∀ j,Measure (W j))
local instance : MeasurableSpace (Σ j,W j) := SumBandSigma W

variable (E : ∀ j,ActualPrincipalCone (a j) ≃ ActualPrincipalCone (b j))
variable (hMass : ∀ j u,(E j u).1 univ = u.1 univ)
variable {p : S → B} {q : ∀ j,V j → B}
variable (L : MarkedPositiveCoordinates G a p q)

private theorem actualSignedCoords_of_positiveSub (u v : SourcePositiveL1 G) (j : J) :
    letI : IsFiniteMeasure u.1 := u.2.1
    letI : IsFiniteMeasure v.1 := v.2.1
    let s : signedGeneratedBand G :=
      ⟨u.1.toSignedMeasure-v.1.toSignedMeasure,signed_diff_mem G u.1 v.1 u.2.2 v.2.2⟩
    L.signedCoordinates s j =
      (positiveCoordinateSlot a (L.equiv u) j).1.toSignedMeasure -
        (positiveCoordinateSlot a (L.equiv v) j).1.toSignedMeasure := by
  let : IsFiniteMeasure u.1 := u.2.1
  let : IsFiniteMeasure v.1 := v.2.1
  let s : signedGeneratedBand G :=
    ⟨u.1.toSignedMeasure-v.1.toSignedMeasure,signed_diff_mem G u.1 v.1 u.2.2 v.2.2⟩
  change (L.coordinateArrow j).signedVal s = _
  rw [(L.coordinateArrow j).signedVal_diff s u.1 v.1 u.2.2 v.2.2 rfl]
  unfold PositiveBandArrow.asSigned
  let : IsFiniteMeasure ((L.coordinateArrow j).map u.1) := (L.coordinateArrow j).finite _ u.2.2
  let : IsFiniteMeasure ((L.coordinateArrow j).map v.1) := (L.coordinateArrow j).finite _ v.2.2
  let : IsFiniteMeasure ((L.equiv u).1 j) := coordinateLaw_finite a (L.equiv u) j
  let : IsFiniteMeasure ((L.equiv v).1 j) := coordinateLaw_finite a (L.equiv v) j
  have hu := finite_signed_conversion_congr (L.coordinateArrow_On j u)
  have hv := finite_signed_conversion_congr (L.coordinateArrow_On j v)
  exact congrArg₂ (· - ·) hu hv

/-- Full signed TV is preserved by the whole old-to-physical
chart. The old formula is the published signed-coordinate theorem;
on the new side it is the proven singular reference sum formula.
No bounded-grid, marked-map assumption, or countable-index restriction. -/
theorem actualWholePhysicalCarrier_signedTV
    (hT : ∀ j (u v : ActualPrincipalCone (a j)),
      (((E j u).1.toSignedMeasure-(E j v).1.toSignedMeasure).totalVariation) univ =
        (u.1.toSignedMeasure-v.1.toSignedMeasure).totalVariation univ)
    (u v : SourcePositiveL1 G) :
    letI : IsFiniteMeasure u.1 := u.2.1
    letI : IsFiniteMeasure v.1 := v.2.1
    let x := actualWholePhysicalCarrier a b E hMass L u
    let y := actualWholePhysicalCarrier a b E hMass L v
    letI : IsFiniteMeasure x.1 := x.2.1
    letI : IsFiniteMeasure y.1 := y.2.1
    ((x.1.toSignedMeasure-y.1.toSignedMeasure).totalVariation) univ =
      (u.1.toSignedMeasure-v.1.toSignedMeasure).totalVariation univ := by
  let : IsFiniteMeasure u.1 := u.2.1
  let : IsFiniteMeasure v.1 := v.2.1
  let U := actualCoordinateConeEquiv a b E hMass (L.equiv u)
  let V := actualCoordinateConeEquiv a b E hMass (L.equiv v)
  change ((sumBandLaw b U).toSignedMeasure - (sumBandLaw b V).toSignedMeasure).totalVariation univ = _
  let s : signedGeneratedBand G :=
    ⟨u.1.toSignedMeasure-v.1.toSignedMeasure,signed_diff_mem G u.1 v.1 u.2.2 v.2.2⟩
  rw [sumBandLaw_TV_coords]
  refine (tsum_congr (fun j => ?_)).trans (L.signedCoordinates_variation s)
  have eq : L.signedCoordinates s j = _ := actualSignedCoords_of_positiveSub a L u v j
  rw [eq]
  exact hT j (positiveCoordinateSlot a (L.equiv u) j) (positiveCoordinateSlot a (L.equiv v) j)

#print axioms actualWholePhysicalCarrier_signedTV
end
end InvariantsAndUniversality.MeasureGeometry.ChangingBase1143



open MeasureTheory Set Function Filter Topology TopologicalSpace
open scoped ENNReal MeasureTheory

namespace InvariantsAndUniversality.MeasureGeometry.ChangingBase1143

open InvariantsAndUniversality.StatisticalExperiments

noncomputable section
variable {S W B Y I J : Type*}
variable [MeasurableSpace S] [MeasurableSpace W] [MeasurableSpace B]
variable [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
variable {G : I → Measure S} {H : J → Measure W}
variable {p : S → B} {q : W → Y}
variable (m : Measure B) (μ : Measure Y) [IsFiniteMeasure μ] [μ.Regular]
variable (F : SourcePositiveL1 G ≃ SourcePositiveL1 H)
variable (hat : {C : Set B // MeasurableSet C} → Clopens Y)
variable (hHat : Function.Surjective hat)
variable (hRadon : ∀ x, μ (hat x : Set Y) = m x.1)
variable (hCuts : ∀ (u : SourcePositiveL1 G) x,
  ((F u).1.map q) (hat x : Set Y) = (u.1.map p) x.1)
variable (hAC : ∀ u : SourcePositiveL1 H, u.1.map q ≪ μ)
variable (hBasis : IsTopologicalBasis {C : Set Y | IsClopen C})

include hHat hRadon hCuts hAC hBasis in
/-- Full original old lifts correspond exactly to full literal
physical Radon lifts. Equality on all physical clopens uses Radon
regularity and the actual exhaustion of clopens by old base events,
not a countable basis or a guessed point-level original map. -/
theorem physicalCarrier_fullMarginal_iff (u : SourcePositiveL1 G) :
    (F u).1.map q = μ ↔ u.1.map p = m := by
  constructor
  · intro h
    ext C hC
    rw [← hCuts u ⟨C,hC⟩,h,hRadon]
  · intro h
    let : IsFiniteMeasure (F u).1 := (F u).2.1
    let : IsFiniteMeasure ((F u).1.map q) := Measure.isFiniteMeasure_map _ _
    let : ((F u).1.map q).Regular := finiteAC_regular_of_finite_regular (hAC (F u))
    apply finiteRegular_eq_of_clopen_basis _ _ hBasis
    intro C hC
    obtain ⟨A,hA⟩ := hHat ⟨C,hC⟩
    have hSet : (hat A : Set Y) = C := congrArg (fun E : Clopens Y => (E : Set Y)) hA
    rw [← hSet,hCuts,h,hRadon]

def physicalCarrier_fullLiftEquiv :
    AllFullBandLifts G p m ≃ AllFullBandLifts H q μ where
  toFun u := ⟨F u.1,(physicalCarrier_fullMarginal_iff m μ F hat hHat hRadon hCuts hAC hBasis u.1).mpr u.2⟩
  invFun u := ⟨F.symm u.1,(physicalCarrier_fullMarginal_iff m μ F hat hHat hRadon hCuts hAC hBasis
    (F.symm u.1)).mp (by simpa only [Equiv.apply_symm_apply] using u.2)⟩
  left_inv u := Subtype.ext (F.symm_apply_apply u.1)
  right_inv u := Subtype.ext (F.apply_symm_apply u.1)

/-- Turn a genuine unmarked map of original full laws into one
of the same scope on the physical charts by conjugation. This
neither assumes nor asserts any marking or affinity of that map. -/
def unmarkedFullLiftMap_viaPhysicalCharts
    {A B C D : Type*} (e : A ≃ C) (f : B ≃ D) (T : A → B) (c : C) : D :=
  f (T (e.symm c))

theorem unmarkedFullLiftMap_viaPhysicalCharts_isometry
    {A B C D : Type*} (e : A ≃ C) (f : B ≃ D) (T : A → B)
    (dA : A → A → ℝ) (dB : B → B → ℝ) (dC : C → C → ℝ) (dD : D → D → ℝ)
    (hA : ∀ a a',dC (e a) (e a') = dA a a')
    (hB : ∀ b b',dD (f b) (f b') = dB b b')
    (hT : ∀ a a',dB (T a) (T a') = dA a a') :
    ∀ c c',dD (unmarkedFullLiftMap_viaPhysicalCharts e f T c)
      (unmarkedFullLiftMap_viaPhysicalCharts e f T c') = dC c c' := by
  intro c c'
  rw [unmarkedFullLiftMap_viaPhysicalCharts,unmarkedFullLiftMap_viaPhysicalCharts,hB,hT]
  simpa only [Equiv.apply_symm_apply] using (hA (e.symm c) (e.symm c')).symm

#print axioms physicalCarrier_fullMarginal_iff
#print axioms physicalCarrier_fullLiftEquiv
#print axioms unmarkedFullLiftMap_viaPhysicalCharts_isometry
end
end InvariantsAndUniversality.MeasureGeometry.ChangingBase1143
