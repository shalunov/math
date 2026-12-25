module

public import IU1143PhysicalInterfaces
public import MarkedSignedCoordinateL1
public import Mathlib.MeasureTheory.Measure.Sub

@[expose] public section

open MeasureTheory Set Function Filter
open scoped ENNReal MeasureTheory

namespace InvariantsAndUniversality.MeasureGeometry.ChangingBase1143
noncomputable section

variable {I X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

private theorem signedTV_split (u v a b c : Measure X)
    [IsFiniteMeasure u] [IsFiniteMeasure v] [IsFiniteMeasure a] [IsFiniteMeasure b]
    [IsFiniteMeasure c] (hu : a+c=u) (hv : b+c=v) (hs : a ⟂ₘ b) :
    (u.toSignedMeasure-v.toSignedMeasure).totalVariation univ = a univ + b univ := by
  let J : JordanDecomposition X := ⟨a,b,hs⟩
  have hj : (u.toSignedMeasure-v.toSignedMeasure).toJordanDecomposition = J := by
    apply SignedMeasure.toJordanDecomposition_eq
    change _ = a.toSignedMeasure-b.toSignedMeasure
    apply sub_eq_sub_iff_add_eq_add.mpr
    rw [← finite_signed_conversion_congr hu, ← finite_signed_conversion_congr hv,
      Measure.toSignedMeasure_add,Measure.toSignedMeasure_add]
    ac_rfl
  rw [SignedMeasure.totalVariation,hj,Measure.add_apply]

/-- An injective measurable insertion with measurable inverse on its range
preserves the original variation of each signed difference. -/
theorem signedTV_map_embedding {p : X → Y} (hp : MeasurableEmbedding p)
    (u v : Measure X) [IsFiniteMeasure u] [IsFiniteMeasure v] :
    ((u.map p).toSignedMeasure-(v.map p).toSignedMeasure).totalVariation univ =
      (u.toSignedMeasure-v.toSignedMeasure).totalVariation univ := by
  let c := u ⊓ v
  let a := u - c
  let b := v - c
  have hu : a+c=u := Measure.sub_add_cancel_of_le inf_le_left
  have hv : b+c=v := Measure.sub_add_cancel_of_le inf_le_right
  have hs : a ⟂ₘ b := finite_measure_meet_residuals_singular u v
  have hu' : a.map p + c.map p = u.map p := by rw [← Measure.map_add _ _ hp.measurable,hu]
  have hv' : b.map p + c.map p = v.map p := by rw [← Measure.map_add _ _ hp.measurable,hv]
  rw [signedTV_split _ _ _ _ _ hu' hv' (hp.mutuallySingular_map hs),
    signedTV_split _ _ _ _ _ hu hv hs,hp.map_apply,hp.map_apply,preimage_univ]

/-- The variation of two finite sums over one disjoint bank is the sum of
the coordinate variations. Countability follows from finiteness of the sums. -/
theorem signedTV_sum_of_pairwise_singular
    (u v : I → Measure X) [∀ i,IsFiniteMeasure (u i)] [∀ i,IsFiniteMeasure (v i)]
    [IsFiniteMeasure (Measure.sum u)] [IsFiniteMeasure (Measure.sum v)]
    (h : ∀ i j, i ≠ j → u i ⟂ₘ v j) :
    ((Measure.sum u).toSignedMeasure-(Measure.sum v).toSignedMeasure).totalVariation univ =
      ∑' i, ((u i).toSignedMeasure-(v i).toSignedMeasure).totalVariation univ := by
  let c (i : I) := u i ⊓ v i
  let a (i : I) := u i - c i
  let b (i : I) := v i - c i
  have hu (i : I) : a i+c i=u i := Measure.sub_add_cancel_of_le inf_le_left
  have hv (i : I) : b i+c i=v i := Measure.sub_add_cancel_of_le inf_le_right
  have hs (i : I) : a i ⟂ₘ b i := finite_measure_meet_residuals_singular (u i) (v i)
  have hu' : Measure.sum a + Measure.sum c = Measure.sum u :=
    (Measure.sum_add_sum a c).trans (congrArg Measure.sum (funext hu))
  have hv' : Measure.sum b + Measure.sum c = Measure.sum v :=
    (Measure.sum_add_sum b c).trans (congrArg Measure.sum (funext hv))
  let : IsFiniteMeasure (Measure.sum a) :=
    isFiniteMeasure_of_le _ ((Measure.le_add_right le_rfl).trans_eq hu')
  let : IsFiniteMeasure (Measure.sum b) :=
    isFiniteMeasure_of_le _ ((Measure.le_add_right le_rfl).trans_eq hv')
  let : IsFiniteMeasure (Measure.sum c) :=
    isFiniteMeasure_of_le _ ((Measure.le_add_left le_rfl).trans_eq hu')
  have ha : CountablyGeneratedAC a (Measure.sum a) :=
    CountablyGeneratedAC.sum_of_finite (CountablyGeneratedAC.generator a)
  have hb : CountablyGeneratedAC b (Measure.sum b) :=
    CountablyGeneratedAC.sum_of_finite (CountablyGeneratedAC.generator b)
  have hsing : Measure.sum a ⟂ₘ Measure.sum b := by
    apply ha.singular_of_each
    intro i
    apply Measure.MutuallySingular.symm
    apply hb.singular_of_each
    intro j
    by_cases e : i = j
    · subst j
      exact (hs i).symm
    · exact ((h i j e).mono Measure.sub_le Measure.sub_le).symm
  rw [signedTV_split _ _ _ _ _ hu' hv' hsing,Measure.sum_apply _ MeasurableSet.univ,
    Measure.sum_apply _ MeasurableSet.univ,← ENNReal.tsum_add]
  exact tsum_congr fun i => (signedTV_split _ _ _ _ _ (hu i) (hv i) (hs i)).symm

variable {V : I → Type*} [∀ i,MeasurableSpace (V i)] (r : ∀ i,Measure (V i))

def sumBandLaw (u : CoordinatePositiveL1 r) : Measure (Σ i,V i) :=
  Measure.sum (fun i => (u.1 i).map (Sigma.mk i))

theorem sumBandLaw_mass (u : CoordinatePositiveL1 r) :
    sumBandLaw r u univ = ∑' i,u.1 i univ := by
  rw [sumBandLaw,Measure.sum_apply _ MeasurableSet.univ]
  exact tsum_congr fun i => by rw [Measure.map_apply (measurable_sumBandMk i) MeasurableSet.univ,preimage_univ]

instance sumBandLaw_finite (u : CoordinatePositiveL1 r) : IsFiniteMeasure (sumBandLaw r u) :=
  ⟨lt_top_iff_ne_top.mpr (by rw [sumBandLaw_mass]; exact u.2.2)⟩

theorem sumBandLaw_mem (u : CoordinatePositiveL1 r) :
    CountablyGeneratedAC (sumBandReferences r) (sumBandLaw r u) := by
  let : IsFiniteMeasure (Measure.sum (fun i => (u.1 i).map (Sigma.mk i))) := sumBandLaw_finite r u
  apply CountablyGeneratedAC.sum_of_finite
  intro i
  exact (CountablyGeneratedAC.generator (sumBandReferences r) i).trans_ac
    ((u.2.1 i).map (measurable_sumBandMk i))

theorem sumBandLaw_map (u : CoordinatePositiveL1 r)
    (k : ∀ i,V i → Y) (hk : ∀ i,Measurable (k i)) :
    (sumBandLaw r u).map (sumBandProjection k) = Measure.sum (fun i => (u.1 i).map (k i)) := by
  have hp := measurable_sumBandProjection k hk
  rw [sumBandLaw,Measure.map_sum hp.aemeasurable]
  exact congrArg Measure.sum (funext fun i => Measure.map_map hp (measurable_sumBandMk i))

theorem sumBandLaw_all_marginals_ac
    (k : ∀ i,V i → Y) (hk : ∀ i,Measurable (k i)) (μ : Measure Y)
    (hμ : ∀ i, (r i).map (k i) ≪ μ) (w : Measure (Σ i,V i))
    (hw : CountablyGeneratedAC (sumBandReferences r) w) :
    w.map (sumBandProjection k) ≪ μ := by
  obtain ⟨K,_,hK⟩ := hw
  have hp := measurable_sumBandProjection k hk
  apply (hK.map hp).trans
  rw [Measure.map_sum hp.aemeasurable]
  apply Measure.absolutelyContinuous_sum_left
  intro j
  rw [sumBandReferences,Measure.map_map hp (measurable_sumBandMk j.1)]
  exact hμ j.1

theorem sumBandLaw_coordinate_finite (u : CoordinatePositiveL1 r) (i : I) :
    IsFiniteMeasure (u.1 i) :=
  ⟨(ENNReal.le_tsum (f := fun j => u.1 j univ) i).trans_lt (lt_top_iff_ne_top.mpr u.2.2)⟩

theorem sumBandLaw_TV_coords (u v : CoordinatePositiveL1 r) :
    letI (i : I) : IsFiniteMeasure (u.1 i) := sumBandLaw_coordinate_finite r u i
    letI (i : I) : IsFiniteMeasure (v.1 i) := sumBandLaw_coordinate_finite r v i
    ((sumBandLaw r u).toSignedMeasure - (sumBandLaw r v).toSignedMeasure).totalVariation univ =
      ∑' i, ((u.1 i).toSignedMeasure - (v.1 i).toSignedMeasure).totalVariation univ := by
  let (i : I) : IsFiniteMeasure (u.1 i) := sumBandLaw_coordinate_finite r u i
  let (i : I) : IsFiniteMeasure (v.1 i) := sumBandLaw_coordinate_finite r v i
  let a := fun i => (u.1 i).map (Sigma.mk i)
  let b := fun i => (v.1 i).map (Sigma.mk i)
  let : IsFiniteMeasure (Measure.sum a) := sumBandLaw_finite r u
  let : IsFiniteMeasure (Measure.sum b) := sumBandLaw_finite r v
  have h (i j : I) (hne : i ≠ j) : a i ⟂ₘ b j :=
    (sumBandReferences_singular r hne).mono_ac ((u.2.1 i).map (measurable_sumBandMk i))
      ((v.2.1 j).map (measurable_sumBandMk j))
  exact (signedTV_sum_of_pairwise_singular a b h).trans
    (tsum_congr fun i => signedTV_map_embedding (measurableEmbedding_sumBandMk i) _ _)

#print axioms sumBandLaw_map
#print axioms sumBandLaw_mem
#print axioms sumBandLaw_all_marginals_ac
#print axioms sumBandLaw_TV_coords
end
end InvariantsAndUniversality.MeasureGeometry.ChangingBase1143
