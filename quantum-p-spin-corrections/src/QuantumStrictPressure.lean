module

public import QuantumOptimizer
public import QuantumJoin

@[expose] public section

open MeasureTheory Filter ProbabilityTheory
open scoped Topology
namespace FiniteOrderHelper.QuantumScore
open JumpVariance FreeQuantum Paper3.Lap Paper3.Cut

theorem Qvalue_eq_original_best {β Γ : ℝ} (hβ : 0 < β) (hΓ : 0 < Γ)
    (p : ℕ) (r : ℝ) :
    Qvalue β Γ p r = Paper3.free β Γ + best (μ β Γ) p β r := by
  have := Paper3.Thermo.bare_fin hβ.le hΓ.le
  rw [Qvalue, best, mu_eq_unitLaw hβ.le hΓ.le,
    score_eq (Paper3.Thermo.bare_pos hβ.le hΓ.le)]

/-- Original strict quantum branch, fixed positive β and Γ, thermodynamic
limit first and then both parities of p. This includes the genuine
distinct-index Hamiltonian and the full printed p⁻² coefficient. -/
theorem strict_quantum_pressure_exact {β Γ : ℝ} (hβ : 0<β) (hΓ : 0<Γ)
    (hq : Paper3.rem β < Paper3.free β Γ) :
    ∃ Φ : ℕ → ℝ,
      (∀ᶠ p in atTop, Tendsto (fun n => Paper3.pressure n p β Γ) atTop (𝓝 (Φ p)) ∧
        Tendsto (fun n => Paper3.Distinct.pressure n p β Γ) atTop (𝓝 (Φ p))) ∧
      Tendsto (fun p : ℕ => (p:ℝ)^2 *
        (Φ p-Paper3.free β Γ-β/2*I β Γ p))
        atTop (𝓝 (variance J (μ β Γ)/(32*Paper3.kappa β Γ^4))) ∧
      Tendsto (fun p : ℕ => (p:ℝ)^2 *
        (Φ p-Paper3.free β Γ-Paper3.quantum1 β Γ/p))
        atTop (𝓝 (Paper3.quantum2 β Γ)) := by
  obtain ⟨b,hb,hp⟩ := quantum_value hβ hΓ hq
  let Φ (p : ℕ) := Qvalue β Γ p (b p)
  have hinc : Tendsto (fun p : ℕ => (p:ℝ)^2 *
      (Φ p-Paper3.free β Γ-β/2*I β Γ p))
      atTop (𝓝 (variance J (μ β Γ)/(32*Paper3.kappa β Γ^4))) := by
    have H := original_variational_increment hβ hΓ hb
    apply H.congr
    intro p
    have ha := lawAction_free hβ.le hΓ.le p
    rw [ha]
    unfold Φ
    rw [Qvalue_eq_original_best hβ hΓ]
    ring
  exact ⟨Φ,hp,hinc, QuantumJoin.add_variational_increment hβ hΓ Φ hinc⟩

/-- The strict quantum clause in Paper3.StrictThermalPressure, for any
pointwise choice of the original lower or upper pressure envelopes. -/
theorem strict_quantum_envelopes_exact {β Γ : ℝ} (hβ : 0<β) (hΓ : 0<Γ)
    (hq : Paper3.rem β < Paper3.free β Γ) (Ψ : ℕ → ℝ)
    (hΨ : ∀ p, Ψ p = Paper3.lower β Γ p ∨ Ψ p = Paper3.upper β Γ p) :
    Tendsto (fun p : ℕ => (p:ℝ)^2 *
      (Ψ p-Paper3.free β Γ-Paper3.quantum1 β Γ/p))
      atTop (𝓝 (Paper3.quantum2 β Γ)) := by
  obtain ⟨Φ,hΦ,_,hlim⟩ := strict_quantum_pressure_exact hβ hΓ hq
  apply hlim.congr'
  filter_upwards [hΦ] with p hp
  have h : Φ p = Ψ p := by
    rcases hΨ p with h | h
    · exact hp.1.liminf_eq.symm.trans h.symm
    · exact hp.1.limsup_eq.symm.trans h.symm
  rw [h]

end FiniteOrderHelper.QuantumScore
#print axioms FiniteOrderHelper.QuantumScore.strict_quantum_pressure_exact
#print axioms FiniteOrderHelper.QuantumScore.strict_quantum_envelopes_exact
