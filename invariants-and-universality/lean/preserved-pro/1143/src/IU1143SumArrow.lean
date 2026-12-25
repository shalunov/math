module
public import IU1143PhysicalInterfaces
public import Mathlib.MeasureTheory.Measure.Sub
@[expose] public section
open MeasureTheory Set Function
open scoped ENNReal NNReal MeasureTheory
namespace InvariantsAndUniversality.MeasureGeometry.ChangingBase1143
open InvariantsAndUniversality.StatisticalExperiments
noncomputable section
variable {I J W Y : Type*} {V : I → Type*} [∀ i, MeasurableSpace (V i)]
variable [MeasurableSpace W] [MeasurableSpace Y]
local instance : MeasurableSpace (Σ i, V i) := SumBandSigma V
variable (R : ∀ i, Measure (V i)) [∀ i, IsFiniteMeasure (R i)]

def componentLaw (u : Measure (Σ i, V i)) [IsFiniteMeasure u] (i : I) : Measure (V i) :=
  (principalRowPiece (sumBandReferences R) u i).comap (Sigma.mk i)

instance componentLaw_finite (u : Measure (Σ i, V i)) [IsFiniteMeasure u] (i : I) :
    IsFiniteMeasure (componentLaw R u i) := by unfold componentLaw; infer_instance

theorem componentLaw_map (u : Measure (Σ i, V i)) [IsFiniteMeasure u] (i : I) :
    (componentLaw R u i).map (Sigma.mk i) = principalRowPiece (sumBandReferences R) u i := by
  let e := measurableEmbedding_sumBandMk (V := V) i
  rw [componentLaw, e.map_comap]
  apply Measure.restrict_eq_self_of_ae_mem
  apply (principalRowPiece_AC (sumBandReferences R) u i).ae_le
  change ∀ᵐ x ∂(R i).map (Sigma.mk i), x ∈ range (Sigma.mk i)
  exact e.ae_map_iff.mpr (Filter.Eventually.of_forall fun x => mem_range_self x)

theorem componentLaw_ac (u : Measure (Σ i, V i)) [IsFiniteMeasure u] (i : I) :
    componentLaw R u i ≪ R i := by
  have h := principalRowPiece_AC (sumBandReferences R) u i
  rw [← componentLaw_map, sumBandReferences] at h
  apply Measure.AbsolutelyContinuous.mk
  intro E _ he
  have hf := measurableEmbedding_sumBandMk (V := V) i
  have hz : (R i).map (Sigma.mk i) (Sigma.mk i '' E) = 0 := by
    rwa [hf.map_apply, hf.injective.preimage_image]
  have h0 := h hz
  rwa [hf.map_apply, hf.injective.preimage_image] at h0

variable (S : I → Measure W)
variable (D : ∀ i, PositiveBandArrow (fun _ : Unit => R i) (fun _ : Unit => S i))

def sumImage (u : Measure (Σ i, V i)) [IsFiniteMeasure u] : Measure W :=
  Measure.sum fun i => (D i).map (componentLaw R u i)

theorem sumImage_ac (u : Measure (Σ i, V i)) [IsFiniteMeasure u] (i : I) :
    (D i).map (componentLaw R u i) ≪ S i := by
  obtain ⟨K, _, hK⟩ := (D i).mem _ ((CountablyGeneratedAC.generator _ ()).trans_ac
    (componentLaw_ac R u i))
  exact hK.trans (Measure.absolutelyContinuous_sum_left fun _ : K => Measure.AbsolutelyContinuous.rfl)

theorem sumImage_add (u v : Measure (Σ i, V i)) [IsFiniteMeasure u] [IsFiniteMeasure v] :
    sumImage R S D (u + v) = sumImage R S D u + sumImage R S D v := by
  unfold sumImage
  rw [Measure.sum_add_sum]
  apply congrArg Measure.sum
  funext i
  have h : componentLaw R (u + v) i = componentLaw R u i + componentLaw R v i := by
    unfold componentLaw principalRowPiece
    rw [finiteBandPart_add, (measurableEmbedding_sumBandMk i).comap_add]
  exact (finiteDecoder_congr (D := (D i).map) _ _ h).trans ((D i).add _ _)

theorem sumImage_smul (a : ℝ≥0) (u : Measure (Σ i, V i)) [IsFiniteMeasure u] :
    sumImage R S D (a • u) = a • sumImage R S D u := by
  have h (i : I) : componentLaw R (a • u) i = a • componentLaw R u i := by
    unfold componentLaw principalRowPiece
    rw [finiteBandPart_smul_nnreal]
    ext E
    rw [(measurableEmbedding_sumBandMk i).comap_apply, Measure.smul_apply, Measure.smul_apply,
      (measurableEmbedding_sumBandMk i).comap_apply]
  ext E hE
  simp only [sumImage, Measure.smul_apply, Measure.sum_apply _ hE, ENNReal.smul_def, smul_eq_mul]
  refine (tsum_congr ?_).trans ENNReal.tsum_mul_left
  intro i
  have eq := (finiteDecoder_congr (D := (D i).map) _ _ (h i)).trans ((D i).smul a _)
  exact congrArg (fun m : Measure W => m E) eq

variable {p : ∀ i, V i → Y} {q : W → Y}
variable (hp : ∀ i, Measurable (p i)) (hq : Measurable q)
variable (mark : ∀ i (v : Measure (V i)) [IsFiniteMeasure v], v ≪ R i →
  ((D i).map v).map q = v.map (p i))

include hp hq mark in
theorem sumImage_mark (u : Measure (Σ i, V i)) [IsFiniteMeasure u]
    (hu : CountablyGeneratedAC (sumBandReferences R) u) :
    (sumImage R S D u).map q = u.map (sumBandProjection p) := by
  have hp' := measurable_sumBandProjection p hp
  ext E hE
  rw [Measure.map_apply hq hE, Measure.map_apply hp' hE, sumImage, Measure.sum_apply _ (hq hE)]
  have h := congrArg (fun w : Measure (Σ i, V i) => w (sumBandProjection p ⁻¹' E))
    (principalRowPieces_sum _ (sumBandReferences_singular R) u hu)
  rw [Measure.sum_apply _ (hp' hE)] at h
  refine (tsum_congr ?_).trans h
  intro i
  rw [← Measure.map_apply hq hE, mark i _ (componentLaw_ac R u i),
    Measure.map_apply (hp i) hE, ← componentLaw_map, Measure.map_apply (measurable_sumBandMk i) (hp' hE)]
  rfl

include hp hq mark in
theorem sumImage_finite (u : Measure (Σ i, V i)) [IsFiniteMeasure u]
    (hu : CountablyGeneratedAC (sumBandReferences R) u) : IsFiniteMeasure (sumImage R S D u) := by
  have h := congrArg (fun w : Measure Y => w univ) (sumImage_mark R S D hp hq mark u hu)
  rw [Measure.map_apply hq MeasurableSet.univ, preimage_univ] at h
  exact ⟨h.trans_lt (measure_lt_top _ _)⟩

variable {H : J → Measure W}

def sumImageArrow (hp : ∀ i, Measurable (p i)) (hq : Measurable q)
    (mark : ∀ i (v : Measure (V i)) [IsFiniteMeasure v], v ≪ R i →
      ((D i).map v).map q = v.map (p i)) (hS : ∀ i, CountablyGeneratedAC H (S i)) :
    PositiveBandArrow (sumBandReferences R) H where
  map := sumImage R S D
  finite u _ hu := sumImage_finite R S D hp hq mark u hu
  mem u _ hu := by
    have h := sumImage_finite R S D hp hq mark u hu
    unfold sumImage at h
    exact CountablyGeneratedAC.sum_of_finite (fun i => (hS i).trans_ac (sumImage_ac R S D u i))
  add := sumImage_add R S D
  smul := sumImage_smul R S D

private theorem finiteSum_singular {A B : Type*} (a : A → Measure W) (b : B → Measure W)
    [IsFiniteMeasure (Measure.sum a)] [IsFiniteMeasure (Measure.sum b)]
    (h : ∀ i j, a i ⟂ₘ b j) : Measure.sum a ⟂ₘ Measure.sum b := by
  have ha := CountablyGeneratedAC.sum_of_finite (CountablyGeneratedAC.generator a)
  have hb := CountablyGeneratedAC.sum_of_finite (CountablyGeneratedAC.generator b)
  exact ha.singular_of_each fun i => (hb.singular_of_each fun j => (h i j).symm).symm

theorem componentLaw_singular (u v : Measure (Σ i, V i)) [IsFiniteMeasure u] [IsFiniteMeasure v]
    (h : u ⟂ₘ v) (i : I) : componentLaw R u i ⟂ₘ componentLaw R v i := by
  have hs : (componentLaw R u i).map (Sigma.mk i) ⟂ₘ (componentLaw R v i).map (Sigma.mk i) := by
    rw [componentLaw_map, componentLaw_map]
    exact h.mono (finiteBandPart_le _ _) (finiteBandPart_le _ _)
  obtain ⟨E, hE, hu, hv⟩ := hs
  have hi := measurable_sumBandMk (V := V) i
  rw [Measure.map_apply hi hE] at hu
  rw [Measure.map_apply hi hE.compl, preimage_compl] at hv
  exact ⟨_, hi hE, hu, hv⟩

theorem sumImageArrow_singular (hS : ∀ i, CountablyGeneratedAC H (S i))
    (hdis : Pairwise (Function.onFun Measure.MutuallySingular S))
    (hs : ∀ i, PreservesPhysicalSingularity (D i)) :
    PreservesPhysicalSingularity (sumImageArrow R S D hp hq mark hS) := by
  intro u v _ _ hu hv h
  have h1 := sumImage_finite R S D hp hq mark u hu
  have h2 := sumImage_finite R S D hp hq mark v hv
  unfold sumImage at h1 h2
  change sumImage R S D u ⟂ₘ sumImage R S D v
  unfold sumImage
  apply finiteSum_singular
  intro i j
  by_cases hij : i = j
  · subst j
    exact hs i _ _ ((CountablyGeneratedAC.generator _ ()).trans_ac (componentLaw_ac R u i))
      ((CountablyGeneratedAC.generator _ ()).trans_ac (componentLaw_ac R v i))
      (componentLaw_singular R u v h i)
  · exact (hdis hij).mono_ac (sumImage_ac R S D u i) (sumImage_ac R S D v j)

section GeneralArrow

variable {X K : Type*} [MeasurableSpace X] {G : K → Measure X}

theorem physicalArrow_overlap {p : X → Y} {q : W → Y}
    (F : PositiveBandArrow G H) (hs : PreservesPhysicalSingularity F)
    (hp : Measurable p) (hq : Measurable q)
    (hm : ∀ (v : Measure X) [IsFiniteMeasure v], CountablyGeneratedAC G v → (F.map v).map q = v.map p)
    (u v : Measure X) [IsFiniteMeasure u] [IsFiniteMeasure v]
    (hu : CountablyGeneratedAC G u) (hv : CountablyGeneratedAC G v) :
    overlapDistance (F.map u) (F.map v) = overlapDistance u v := by
  have mass (a : Measure X) [IsFiniteMeasure a] (ha : CountablyGeneratedAC G a) :
      F.map a univ = a univ := by
    have e := congrArg (fun w : Measure Y => w univ) (hm a ha)
    rwa [Measure.map_apply hq MeasurableSet.univ, Measure.map_apply hp MeasurableSet.univ,
      preimage_univ, preimage_univ] at e
  let c := u ⊓ v
  have hc : CountablyGeneratedAC G c := hu.mono inf_le_left
  have hf := F.finite c hc
  have hd := hs (u-c) (v-c) (hu.mono Measure.sub_le) (hv.mono Measure.sub_le)
    (finite_measure_meet_residuals_singular u v)
  have ha := (F.add c (u-c)).symm.trans (finiteDecoder_congr (D := F.map) _ _
    ((add_comm _ _).trans (Measure.sub_add_cancel_of_le (show c ≤ u from inf_le_left))))
  have hb := (F.add c (v-c)).symm.trans (finiteDecoder_congr (D := F.map) _ _
    ((add_comm _ _).trans (Measure.sub_add_cancel_of_le (show c ≤ v from inf_le_right))))
  have hi : F.map u ⊓ F.map v = F.map c := by
    rw [← ha, ← hb, finite_measure_common_inf_of_singular _ _ _ hd]
  unfold overlapDistance
  rw [hi, mass c hc, mass u hu]

end GeneralArrow
#print axioms sumImageArrow_singular
#print axioms physicalArrow_overlap

end
end InvariantsAndUniversality.MeasureGeometry.ChangingBase1143
