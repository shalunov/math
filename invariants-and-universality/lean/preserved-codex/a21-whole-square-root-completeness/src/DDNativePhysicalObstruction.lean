import DDNativePhysicalTransfer

open ToralAbC Set Filter MeasureTheory Function
namespace ToralAbC.Nested.DualGauge.Native
open Symbolic Branch Decoration ToralAbC.Nested.Descent.Shift
local instance : MeasurableSpace Letter := borel Letter
local instance : BorelSpace Letter := ⟨rfl⟩

theorem physical_itinerary_backward (T : Trees) (e : Tolerances) (x : Torus) :
    torusItinerary T e ((realized e T).torus.symm x) = back (torusItinerary T e x) := by
  have H := torusItinerary_equivariant T e ((realized e T).torus.symm x)
  rw [Homeomorph.apply_symm_apply] at H
  simpa only [back_step] using (congrArg back H).symm

theorem physical_reversal_implies_branch (T : Trees) (e : Tolerances)
    {g : Tape Letter → Torus} (hg : MeasurePreserving g (torusItineraryLaw T e) area)
    (hl : ∀ᵐ x ∂area, g (torusItinerary T e x) = x)
    {r : Torus → Torus} (hr : MeasurePreserving r area area)
    (hrev : ∀ᵐ x ∂area, r ((realized e T).torus x) = (realized e T).torus.symm (r x)) :
    HasBranch T := by
  let f := torusItinerary T e
  let ν := torusItineraryLaw T e
  let _ : IsProbabilityMeasure ν := torusItineraryLaw_isProbability T e
  have hf : MeasurePreserving f area ν := ⟨torusItinerary_measurable T e,rfl⟩
  have H := Paired.Native.inverse_aeSemiconj hf hg.measurable (realized e T).law
    Paired.step_continuous.measurable (torusItinerary_equivariant T e) hl
  let R := f ∘ r ∘ g
  have hR : MeasurePreserving R ν ν := hf.comp (hr.comp hg)
  apply Paired.reversal_implies_branch T e (torusItinerary_stationary T e)
    (physical_paths T e) hR.measurable.aemeasurable hR.map_eq
  filter_upwards [H, hg.quasiMeasurePreserving.ae hrev] with x hx hy
  change f (r (g (ToralAbC.Nested.Descent.Shift.step x))) = back (f (r (g x)))
  rw [hx]
  change f (r ((realized e T).torus (g x))) = _
  rw [hy]
  exact physical_itinerary_backward T e (r (g x))

#print axioms physical_reversal_implies_branch
end ToralAbC.Nested.DualGauge.Native
