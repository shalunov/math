import CohenSpectrum16412
import SpectrumAdapter

/-! An application check only. The consumer and its proof come from the
received §16.4.12 archive. No new result at §16.4.12 is declared here. -/
set_option autoImplicit false
set_option warningAsError true

universe u
open IU16410 InvariantsUniversality.CohenSpectrum
variable {E : IU16410.CohenExtension.{u}} (R : TraceRealization E) (names : OrdinarySubsetNames E)
#check printed_16412_exact_spectrum (R.toSpectrum names)
#print axioms printed_16412_exact_spectrum
