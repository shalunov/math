import ExactSpectrum16412
import FixedResult16410

/-! Same witness as the original published §16.4.10 consistency endpoint.
Its four open inputs are kept verbatim. -/
set_option autoImplicit false
set_option warningAsError true
namespace IU16410.Spectrum

theorem from_16410
    (constructible : ConZFC → Consistent (fun V => V.GCH))
    (realize : ExtensionRealization)
    (metrics : ∀ V : ZFCModel.{0}, V.GCH → MetricInputs V)
    (central : ∀ V : ZFCModel.{0}, CentralOmission V)
    (h : ConZFC) :
    ∃ E : CohenExtension.{0}, Contrast E ∧ ExactSpectrum E.extension := by
  obtain ⟨⟨E,m⟩,_⟩ := fixed_cardinal_contrast_16410 constructible realize metrics central h
  exact ⟨E,m,printed_16412 E m⟩

end IU16410.Spectrum
