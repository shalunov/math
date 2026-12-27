import DDNativePhysicalWeak
import DDNativeErgodicTransfer
import DDNativeAEInverse
open ToralAbC Set Filter MeasureTheory Function
namespace ToralAbC.Nested.DualGauge.Native
open Symbolic Decoration ToralAbC.Nested.Descent.Shift
local instance : MeasurableSpace Letter := borel Letter
local instance : BorelSpace Letter := ⟨rfl⟩

theorem physical_product_ergodic_of_aeInverse (T : Trees) (e : Tolerances)
    {g : Tape Letter → Torus} (hg : MeasurePreserving g (torusItineraryLaw T e) area)
    (hl : ∀ᵐ x ∂area, g (torusItinerary T e x) = x) :
    Ergodic (Prod.map ((realized e T).torus : Torus → Torus) (realized e T).torus)
      (area.prod area) := by
  let _ := torusItineraryLaw_isProbability T e
  exact Paired.Native.productErgodic_of_aeInverse
    ⟨torusItinerary_measurable T e, rfl⟩ hg (realized e T).law
    Paired.step_continuous.measurable (torusItinerary_equivariant T e) hl
    (physical_factor_product_ergodic T e)

theorem physical_product_ergodic_of_conull_injOn (T : Trees) (e : Tolerances)
    {S : Set Torus} (hS : MeasurableSet S) (hfull : ∀ᵐ x ∂area, x ∈ S)
    (hinj : Set.InjOn (torusItinerary T e) S) :
    Ergodic (Prod.map ((realized e T).torus : Torus → Torus) (realized e T).torus)
      (area.prod area) := by
  obtain ⟨g,hg,hl,_⟩ := Paired.Native.ae_measurable_inverse_of_injOn
    (torusItinerary_measurable T e) hS hfull hinj
  exact physical_product_ergodic_of_aeInverse T e hg hl

theorem physical_ergodic_of_conull_injOn (T : Trees) (e : Tolerances)
    {S : Set Torus} (hS : MeasurableSet S) (hfull : ∀ᵐ x ∂area, x ∈ S)
    (hinj : Set.InjOn (torusItinerary T e) S) :
    Ergodic ((realized e T).torus : Torus → Torus) area :=
  measurePreserving_fst.ergodic_of_ergodic_semiconj
    (physical_product_ergodic_of_conull_injOn T e hS hfull hinj)
    (realized e T).law.measurable (fun _ => rfl)

#print axioms physical_product_ergodic_of_conull_injOn
#print axioms physical_ergodic_of_conull_injOn
end ToralAbC.Nested.DualGauge.Native
