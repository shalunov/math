module

public import IU1143PhysicalInterfaces

@[expose] public section

open MeasureTheory Set Function Filter
open scoped ENNReal NNReal MeasureTheory

namespace InvariantsAndUniversality.MeasureGeometry.ChangingBase1143

open InvariantsAndUniversality.StatisticalExperiments
noncomputable section

variable {I K J W : Type*} {V : I → Type*}
variable [∀ i,MeasurableSpace (V i)] [MeasurableSpace W]
local instance : MeasurableSpace (Σ i,V i) := SumBandSigma V
variable (r : ∀ i,Measure (V i))
variable {G : K → Measure (Σ i,V i)} {H : J → Measure W}
variable (F : PositiveBandArrow G H)
variable (hG : ∀ i, CountablyGeneratedAC G (sumBandReferences r i))

theorem oneSlotAC (i : I) {v : Measure (V i)}
    (hv : CountablyGeneratedAC (fun _ : Unit => r i) v) : v ≪ r i := by
  obtain ⟨N,_,hN⟩ := hv
  exact hN.trans
    (Measure.absolutelyContinuous_sum_left fun _ : N => Measure.AbsolutelyContinuous.rfl)

include hG in
theorem physicalSourceSlot_in_originalBand (i : I) {v : Measure (V i)} (hv : v ≪ r i) :
    CountablyGeneratedAC G (v.map (Sigma.mk i)) :=
  (hG i).trans_ac (hv.map_of_aemeasurable (measurable_sumBandMk i).aemeasurable)


/-- Restriction of the distinguished extracted section to the
actual principal summand's physical inclusion in the original
disjoint-union chart. This is not an independent per-slot section. -/
def physicalSourceSlotArrow (i : I) : PositiveBandArrow (fun _ : Unit => r i) H where
  map v _ := F.map (v.map (Sigma.mk i))
  finite v _ hv := F.finite _ (physicalSourceSlot_in_originalBand r hG i (oneSlotAC r i hv))
  mem v _ hv := F.mem _ (physicalSourceSlot_in_originalBand r hG i (oneSlotAC r i hv))
  add v w := by
    intro _ _
    exact (finiteDecoder_congr (D := F.map) _ _ (Measure.map_add v w (measurable_sumBandMk i))).trans
      (F.add _ _)
  smul c v := by
    intro _
    exact (finiteDecoder_congr (D := F.map) _ _
      (Measure.map_smul c (μ := v) (measurable_sumBandMk i).aemeasurable)).trans (F.smul c _)

theorem physicalSourceSlotArrow_singular (hF : PreservesPhysicalSingularity F) (i : I) :
    PreservesPhysicalSingularity (physicalSourceSlotArrow r F hG i) := by
  intro a b _ _ ha hb h
  have hMap : a.map (Sigma.mk i) ⟂ₘ b.map (Sigma.mk i) := by
    obtain ⟨D,hD,haD,hbD⟩ := h
    have hf := measurableEmbedding_sumBandMk (V := V) i
    let C := (Sigma.mk i : V i → Σ j, V j) '' D
    have hC : MeasurableSet C := hf.measurableSet_image' hD
    refine ⟨C,hC,?_,?_⟩
    · rwa [Measure.map_apply hf.measurable hC,hf.injective.preimage_image]
    · rwa [Measure.map_apply hf.measurable hC.compl,preimage_compl,hf.injective.preimage_image]
  exact hF _ _ (physicalSourceSlot_in_originalBand r hG i (oneSlotAC r i ha))
    (physicalSourceSlot_in_originalBand r hG i (oneSlotAC r i hb)) hMap

theorem physicalSourceSlots_targetReferences_singular [∀ i,IsFiniteMeasure (r i)] (hF : PreservesPhysicalSingularity F) :
    Pairwise (Function.onFun Measure.MutuallySingular
      (fun i => (physicalSourceSlotArrow r F hG i).map (r i))) := by
  intro i j hne
  change F.map (sumBandReferences r i) ⟂ₘ F.map (sumBandReferences r j)
  exact hF _ _ (hG i) (hG j) (sumBandReferences_singular r hne)

theorem physicalSourceSlotArrow_channel {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {p : ∀ i,V i → X} {q : W → Y}
    (hp : ∀ i,Measurable (p i)) {m : Measure X} {n : Measure Y}
    (L : PositiveBandArrow (fun _ : K => m) (fun _ : K => n))
    (hL : ∀ (u : Measure (Σ i,V i)) [IsFiniteMeasure u],CountablyGeneratedAC G u →
      (F.map u).map q = L.map (u.map (sumBandProjection p)))
    (i : I) (u : Measure (V i)) [IsFiniteMeasure u] (hu : u ≪ r i) :
    ((physicalSourceSlotArrow r F hG i).map u).map q = L.map (u.map (p i)) := by
  have h := hL (u.map (Sigma.mk i)) (physicalSourceSlot_in_originalBand r hG i hu)
  change (F.map (u.map (Sigma.mk i))).map q = _
  exact h.trans (finiteDecoder_congr (D := L.map) _ _
    (Measure.map_map (measurable_sumBandProjection p hp) (measurable_sumBandMk i)))

#print axioms physicalSourceSlotArrow
#print axioms physicalSourceSlotArrow_singular
#print axioms physicalSourceSlotArrow_channel
end
end InvariantsAndUniversality.MeasureGeometry.ChangingBase1143
