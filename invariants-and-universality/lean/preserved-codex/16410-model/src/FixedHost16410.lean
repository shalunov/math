import NativePositive
import NativeContrast
import BeyondMetrizableHostsExact

/-! The GCH producer for §16.4.10 at the exact nominal interface of §16.4.11. -/
set_option autoImplicit false
set_option warningAsError true

namespace InvariantsUniversality.OmittedGroup.Metric
open scoped Cardinal Ordinal
universe u

/-- The same host and the same embeddings, with the instance arguments
in the order used by the receiver. -/
theorem fixedHost_iff :
    HasUniversalMetrizableSIN (ℵ_ (ω_ 1) : Cardinal.{u}) ↔
      ExistsUniversalMetrizableSIN fixedK.{u} := by
  constructor
  · rintro ⟨H, g, t, tg, m, sin, w, embeds⟩
    exact ⟨H, g, t, m, tg, sin, w, fun G _ _ _ _ => embeds G⟩
  · rintro ⟨H, g, t, m, tg, sin, w, embeds⟩
    exact ⟨H, g, t, tg, m, sin, w, fun G _ _ _ _ => embeds G⟩

theorem gch_fixedHost : GCH.{u} → HasUniversalMetrizableSIN (ℵ_ (ω_ 1) : Cardinal.{u}) :=
  fun h => fixedHost_iff.mpr (fixedK_metrizableSIN_positive h)

theorem continuum_no_fixedHost (hc : Cardinal.continuum.{u} = ℵ_ (ω_ 1)) :
    ¬ HasUniversalMetrizableSIN (ℵ_ (ω_ 1) : Cardinal.{u}) :=
  fun h => (fixedK_negative hc).2 (fixedHost_iff.mp h)

end InvariantsUniversality.OmittedGroup.Metric
