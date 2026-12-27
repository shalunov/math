import J223Bind
import IU222SectionsAD

/- The two imports have separate source orders and receipts. -/
open IU823FO IU222FO IU223FO
noncomputable section
namespace IU223FO.Path
universe u
variable {M : Model.{u}} {I J a H S₀ : M.obj}

theorem internal_from_readers (ad : AD M) (zero : ZeroOne M)
    (c : CountableIn M I) (q : CountableIn M J)
    (f : Family M I J H) (s : Supports M I J a H S₀) :
    Conclusion M I J a H S₀ :=
  bind_readers IU222FO.sections_of_ad (@IU222FO.Dyadic.sample_null) ad zero c q f s

theorem internal_from_inputs (ad : AD M) (zero : ZeroOne M) (sl : FiniteSlices M)
    (c : CountableIn M I) (q : CountableIn M J)
    (capture : ¬ FiniteIn M I → CaptureFor M I) (a : M.obj) (f : Family M I J H) :
    ∃ S₀, Supports M I J a H S₀ ∧ EssentialAt M I J a H S₀ ∧ Conclusion M I J a H S₀ :=
  bind_inputs IU222FO.sections_of_ad (@IU222FO.Dyadic.sample_null)
    ad zero sl c q capture a f

end IU223FO.Path

#print axioms IU223FO.Path.internal_from_readers
#print axioms IU223FO.Path.internal_from_inputs
