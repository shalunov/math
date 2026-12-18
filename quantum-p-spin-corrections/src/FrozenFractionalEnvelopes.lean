module

public import FrozenPureFinal
public import FrozenOriginalWarmUpper
public import FrozenTwoSided

@[expose] public section

noncomputable section
open Filter
open scoped Topology
namespace Paper3.FrozenShort

/-- Only the exact physical N-first crop gluing inequality remains to
    instantiate this frozen-envelope theorem. The fractional estimate
    and physical variational coefficient are proved in its imports. -/
theorem strict_frozen_envelopes_from_physical_join {β Γ : ℝ} (hβ : 2*a<β) (hΓ : 0≤Γ)
    (hstrict : free β Γ<rem β)
    (hPhysical : ∀ (p m : ℕ) {δ b : ℝ}, 0<δ → 2≤m+1 → 0<b →
      ((m+1:ℕ):ℝ)*Real.sqrt b≤1/2 → blockEta (m+1) b≤1 →
      cropUpper (((m:ℝ)+1)*δ) Γ b b p≤
        (((m+1:ℕ):ℝ)/2-1)*Real.log 2 + (((m+1:ℕ):ℝ)/2)*
          cropUpper (2*δ) Γ (2*b) (2*blockEta (m+1) b-(blockEta (m+1) b)^2) p)
    (Φ : ℕ → ℝ) (hΦ : ∀ p, Φ p=Paper3.lower β Γ p ∨ Φ p=Paper3.upper β Γ p) :
    Tendsto (fun p : ℕ => (p:ℝ)*(Φ p-(β*a-Real.log 2))) atTop (𝓝 (frozen1 β Γ)) := by
  have hβ0 : 0≤β := by linarith [a_pos]
  have hUp := frozen_upper_assemble hβ hΓ hstrict hPhysical
      (fun hL hL' => FrozenFraction.actual_shorter_circle_upper hL hL' hΓ)
  exact frozen_envelopes_of_upper hβ0 hΓ (fun ε hε => (hUp ε hε).mono (fun _ h => h.1)) Φ hΦ

end Paper3.FrozenShort
#print axioms Paper3.FrozenShort.strict_frozen_envelopes_from_physical_join
