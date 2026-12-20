module

public import SKFockFoldedOscillatorBath
public import SKMehlerMatsubara

@[expose] public section


noncomputable section

namespace SKFock

/-- Literal unit-mass Mehler covariance in the exact exponential folding
used for the cutoff. Multiplication by c²=2Ωg² produces g² times this
folded shape; it is not an additional response approximation. -/
theorem actual_mehler_folded_oscillator {Ω β : ℝ} (hΩ : 0<Ω) (hb : 0<β) (t : ℝ) :
    (2*Ω)*SK.PhysicalRenewal.Mehl.loopGreen Ω β t = foldedOsc Ω β t := by
  let a := Ω*β/2
  let u := Ω*(t-β/2)
  have ha : 0<a := by dsimp [a]; positivity
  have hs : 0<Real.sinh a := Real.sinh_pos_iff.mpr ha
  have hne : Real.exp a-Real.exp (-a) ≠ 0 := by
    have := Real.sinh_pos_iff.mpr ha
    rw [Real.sinh_eq] at this
    linarith
  have hh : 1-Real.exp (-Ω*β) ≠ 0 := (foldedOsc_denom_pos hΩ hb).ne'
  have h₁ : Real.exp (-Ω*t) = Real.exp (-a) * Real.exp (-u) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [a,u]
    ring
  have h₂ : Real.exp (-Ω*(β-t)) = Real.exp (-a) * Real.exp u := by
    rw [← Real.exp_add]
    congr 1
    dsimp [a,u]
    ring
  have h₃ : 1-Real.exp (-Ω*β) =
      Real.exp (-a)*(Real.exp a-Real.exp (-a)) := by
    rw [mul_sub,← Real.exp_add,← Real.exp_add]
    have z : -a+a=0 := by ring
    have q : -a + -a = -Ω*β := by dsimp [a]; ring
    rw [z,q,Real.exp_zero]
  change (2*Ω)*(Real.cosh u/(2*Ω*Real.sinh a)) =
    (Real.exp (-Ω*t)+Real.exp (-Ω*(β-t)))/(1-Real.exp (-Ω*β))
  rw [h₁,h₂,h₃,Real.cosh_eq,Real.sinh_eq]
  field_simp [hΩ.ne',hne,(Real.exp_pos (-a)).ne']
  ring

theorem actual_mehler_folded_on_clock {Ω β : ℝ} (hΩ : 0<Ω) (hb : 0<β)
    (t g : ℝ) (ht : t ∈ Set.Icc (0:ℝ) β) :
    (2*Ω*g^2)*SK.PhysicalRenewal.Mehl.loopGreen Ω β t = g^2*periodicOsc Ω β t := by
  rw [periodicOsc_agree Ω β t hb ht, ← actual_mehler_folded_oscillator hΩ hb t]
  ring

end SKFock

#print axioms SKFock.actual_mehler_folded_oscillator
#print axioms SKFock.actual_mehler_folded_on_clock
