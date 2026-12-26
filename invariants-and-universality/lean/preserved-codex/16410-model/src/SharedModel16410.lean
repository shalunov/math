import OrdinaryJoin16410
import FixedResult16410
import FixedHost16410

/-! The shared §16.4.10 interface. No application theorem is reproved. -/
set_option autoImplicit false
set_option warningAsError true

namespace IU16410.GenericPair
universe u
variable (E : GenericPair.{u}) (r : E.relationNames) (g : E.ground.GCH)

theorem ordinary_reads : OrdinarySubsetNames (E.cohen r g) :=
  complete_ordinary E g (E.preservation r) r

/-- A faithful ambient realization is still necessary. Neither a countable
ground nor its external filter alone is such a realization. -/
noncomputable def spectrum (R : TraceRealization (E.cohen r g)) :
    InvariantsUniversality.CohenSpectrum.CohenExtension
      InvariantsUniversality.OmittedGroup.fixedK.{u} :=
  R.toSpectrum (E.ordinary_reads r g)

theorem spectrum_filter (R : TraceRealization (E.cohen r g)) (q : P.{u}) :
    q ∈ (E.spectrum r g R).forcing.G ↔
      E.extension.mem (E.includeGround (R.elem R.oldP q).val) E.generic := Iff.rfl

end IU16410.GenericPair
