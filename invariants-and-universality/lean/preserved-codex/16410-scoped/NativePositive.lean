import GroundDoucha
import FixedCardinal
import GroundPart

/-! The positive half of §16.4.10 for the native Lean group and metric types. -/

set_option autoImplicit false
set_option warningAsError true

universe u

namespace InvariantsUniversality.OmittedGroup

theorem fixedK_metrizableSIN_positive (h : GCH.{u}) :
    Metric.ExistsUniversalMetrizableSIN fixedK.{u} :=
  Metric.existsUniversalMetrizableSIN_of_doucha
    (Metric.douchaAt_of_power (Cardinal.aleph0_lt_aleph_one.trans alephOne_lt_fixedK)
      (fixedK_power h) (fixedK_sequence h))

/-- Both kinds of host exist under the same ground cardinal arithmetic. -/
theorem fixedK_positive (h : GCH.{u}) :
    ExistsUniversalAbstract fixedK.{u} ∧ Metric.ExistsUniversalMetrizableSIN fixedK.{u} :=
  ⟨existsUniversalAbstract_of_power (Cardinal.aleph0_lt_aleph_one.trans alephOne_lt_fixedK)
    (fixedK_power h) (fixedK_sequence h), fixedK_metrizableSIN_positive h⟩

end InvariantsUniversality.OmittedGroup

#print axioms InvariantsUniversality.OmittedGroup.fixedK_metrizableSIN_positive
#print axioms InvariantsUniversality.OmittedGroup.fixedK_positive
