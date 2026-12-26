import InternalTopology16411
import FixedResult16410

/-! Apply the published §16.4.10 adapters on the original CohenModel
carrier. No model is obtained from consistency alone. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
namespace IU16411
open IU16410

theorem model_transfer
    (constructible : ConZFC → Consistent (fun V => V.GCH))
    (realize : ExtensionRealization)
    (metrics : ∀ V : ZFCModel.{0}, V.GCH → MetricInputs V)
    (central : ∀ V : ZFCModel.{0}, CentralOmission V)
    (h : ConZFC) :
    (∃ E : CohenExtension.{0}, Contrast E ∧ AllSINAtK E.ground ∧ ¬ AllSINAtK E.extension) ∧
    Independent AllSINAtK :=
  internal_comparison (Hull.prepare constructible) (forcing_of_realization realize)
    (fun V g => (metrics V g).toSources) (fun V => negativeSources_of_central V (central V)) h

end IU16411
