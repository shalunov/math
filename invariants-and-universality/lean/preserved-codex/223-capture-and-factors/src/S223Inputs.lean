import J223Internal
import IU222ZeroOne
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Slice
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}

theorem supplied_zero (M : Model.{u}) (ad : AD M) : ZeroOne M :=
  IU222FO.zero_one_of_ad M ad

theorem supplied_sections : Path.SectionSource.{u} := IU222FO.sections_of_ad
theorem supplied_sample : Path.SampleSource.{u} := @IU222FO.Dyadic.sample_null

theorem from_readers (ad : AD M) (c : CountableIn M I) (q : CountableIn M J)
    {S₀ : M.obj} (f : Family M I J H) (s : Supports M I J a H S₀) :
    Path.Conclusion M I J a H S₀ :=
  Path.internal_from_readers ad (supplied_zero M ad) c q f s

theorem from_inputs (ad : AD M) (sl : FiniteSlices M)
    (c : CountableIn M I) (q : CountableIn M J)
    (capture : ¬ FiniteIn M I → CaptureFor M I) (a : M.obj) (f : Family M I J H) :
    ∃ S₀, Supports M I J a H S₀ ∧ EssentialAt M I J a H S₀ ∧ Path.Conclusion M I J a H S₀ :=
  Path.internal_from_inputs ad (supplied_zero M ad) sl c q capture a f

end IU223FO.Slice
