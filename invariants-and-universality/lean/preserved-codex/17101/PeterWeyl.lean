import HilbertAction
import HaarAverage
import Spectral
import LinearQuotient

namespace IU17101

/-- The point-separating part of Peter–Weyl for the compact metric groups here.
Left translation moves the distance function in real L². Averaging the rank-one
operator of that vector gives an equivariant compact self-adjoint operator.
One of its nonzero eigenspaces detects the translation. -/
theorem peter_weyl : SeparatesPoints := by
  intro G hG x hx
  obtain ⟨E, n, ip, c, ρ, hiso, hc, v, hv⟩ := hilbert_action G x hx
  obtain ⟨T, ht, hs, hcomm, hker⟩ := haar_average G ρ hiso hc v
  exact spectral G ρ hiso hc x v hv T ht hs hcomm hker

end IU17101
