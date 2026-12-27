import DDNativePhysicalObstruction
import DGNativeGraphConsumer
import A21WeakRelabel

open ToralAbC Set Filter MeasureTheory Function
namespace ToralAbC.Nested.DualGauge.Native
open Symbolic Branch Decoration ToralAbC.Nested.Descent.Shift
open IUAppendixA21MeasureSwap A21Weak
local instance : MeasurableSpace Letter := borel Letter
local instance : BorelSpace Letter := ⟨rfl⟩

theorem physical_conjugacy_of_symbolic_reversal (T : Trees) (e : Tolerances)
    {g : Tape Letter → Torus} (hg : MeasurePreserving g (torusItineraryLaw T e) area)
    (hl : ∀ᵐ x ∂area, g (torusItinerary T e x) = x)
    (hb : ∀ᵐ y ∂torusItineraryLaw T e, torusItinerary T e (g y) = y)
    (R : Paired.Reversal (torusItineraryLaw T e)) :
    AEConjugate (equivAsAuto (realized e T).torus.toEquiv)
      (equivAsAuto (realized e T).torus.toEquiv.symm) area area := by
  let f := torusItinerary T e
  let ν := torusItineraryLaw T e
  have hf : MeasurePreserving f area ν := ⟨torusItinerary_measurable T e,rfl⟩
  let r := g ∘ R.fwd ∘ f
  let s := g ∘ R.inv ∘ f
  have hr : MeasurePreserving r area area := hg.comp (R.to_pres.comp hf)
  have hs : MeasurePreserving s area area := hg.comp (R.inv_pres.comp hf)
  have H := Paired.Native.inverse_aeSemiconj hf hg.measurable (realized e T).rlaw
    Paired.back_continuous.measurable (physical_itinerary_backward T e) hl
  refine ⟨r,s,hr,hs,?_,?_,?_⟩
  · filter_upwards [(R.to_pres.comp hf).quasiMeasurePreserving.ae hb,
      hf.quasiMeasurePreserving.ae R.left,hl] with x h₁ h₂ h₃
    change g (R.inv (f (g (R.fwd (f x))))) = x
    change f (g (R.fwd (f x))) = R.fwd (f x) at h₁
    change g (f x) = x at h₃
    rw [h₁,h₂,h₃]
  · filter_upwards [(R.inv_pres.comp hf).quasiMeasurePreserving.ae hb,
      hf.quasiMeasurePreserving.ae R.right,hl] with x h₁ h₂ h₃
    change g (R.fwd (f (g (R.inv (f x))))) = x
    change f (g (R.inv (f x))) = R.inv (f x) at h₁
    change g (f x) = x at h₃
    rw [h₁,h₂,h₃]
  · filter_upwards [hf.quasiMeasurePreserving.ae R.intertwines,
      (R.to_pres.comp hf).quasiMeasurePreserving.ae H] with x h₁ h₂
    change g (R.fwd (f ((realized e T).torus x))) =
      (realized e T).torus.symm (g (R.fwd (f x)))
    rw [show f ((realized e T).torus x) = ToralAbC.Nested.Descent.Shift.step (f x) from
      torusItinerary_equivariant T e x, h₁]
    exact h₂

theorem physical_conjugacy_iff_symbolic_branch (T : Trees) (e : Tolerances)
    {S : Set Torus} (hS : MeasurableSet S) (hfull : ∀ᵐ x ∂area, x ∈ S)
    (hinj : Set.InjOn (torusItinerary T e) S)
    (hpos : HasBranch T → Nonempty (Paired.Reversal (torusItineraryLaw T e))) :
    AEConjugate (equivAsAuto (realized e T).torus.toEquiv)
      (equivAsAuto (realized e T).torus.toEquiv.symm) area area ↔ HasBranch T := by
  obtain ⟨g,hg,hl,hb⟩ := Paired.Native.ae_measurable_inverse_of_injOn
    (torusItinerary_measurable T e) hS hfull hinj
  constructor
  · rintro ⟨r,_,hr,_,_,_,hrev⟩
    exact physical_reversal_implies_branch T e hg hl hr hrev
  · intro h
    obtain ⟨R⟩ := hpos h
    exact physical_conjugacy_of_symbolic_reversal T e hg hl hb R

#print axioms physical_conjugacy_iff_symbolic_branch
end ToralAbC.Nested.DualGauge.Native
