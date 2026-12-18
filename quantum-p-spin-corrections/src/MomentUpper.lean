module

public import TraceScalar
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace Paper3.UnfrozenUpper

def occMoment (L Γ gamma : ℝ) (B : Set ℝ) : ℝ :=
  let C := Icc (0:ℝ) L \ B
  let ell := volume.real C
  ∫ ω, Real.exp (-gamma*occFold C ω*(ell-occFold C ω)) ∂Paper3.bare L Γ

theorem kept_length {L : ℝ} (hL : 0≤L) {B : Set ℝ} (hB : MeasurableSet B)
    (hBL : B⊆Icc 0 L) : volume.real (Icc (0:ℝ) L \ B) = L-volume.real B := by
  rw [measureReal_sdiff hBL hB measure_Icc_lt_top.ne]
  simp [Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal hL]

/-- Finite-parameter log moment envelope. δ>0 and the fixed neighbor
    width η are held through the large-p limit. -/
theorem physical_log_upper {L Γ p a delta eta c : ℝ}
    (hL : 0<L) (hΓ : 0≤Γ) (hp : 0<p) (ha : 0<a) (hd : 0<delta) (hd' : delta<1)
    (he : 0<eta) (heL : eta<L)
    {B : Set ℝ} (hB : MeasurableSet B) (hBL : B⊆Icc 0 L)
    (hw : volume.real B≤L/2) (hw' : volume.real B≤eta/2)
    (hc : Γ^2*(6*eta)*Real.cosh (L*Γ) +
        Γ*Real.sinh (L*Γ)*Real.exp (-(p*(a*eta*L/8))) ≤ c)
    (hpos : 0<occMoment L Γ (p*a) B) :
    Real.log (occMoment L Γ (p*a) B) - c*volume.real B ≤
      Γ^2/(p*a*(1-delta)) +
      Real.exp (-(p*(a*(1-delta)*L^2/4))) +
      Real.cosh (L*Γ)*Real.exp (-(p*(a*delta*L^2/8))) := by
  let C := Icc (0:ℝ) L \ B
  let ell := volume.real C
  let w := volume.real B
  let k := p*a*(1-delta)*ell
  have hell : L/2≤ell := by dsimp [ell,C]; rw [kept_length hL.le hB hBL]; linarith
  have hell0 : 0<ell := lt_of_lt_of_le (by positivity) hell
  have hw0 : 0≤w := measureReal_nonneg
  have hd0 : 0<1-delta := by linarith
  have hk : 0<k := by dsimp [k]; positivity
  have hq := full_loop_quadratic_envelope hL.le hΓ (show 0≤p*a by positivity) hd.le hd'.le he heL hB hBL
  change occMoment L Γ (p*a) B ≤
      Paper3.Cut.partition ell Γ (tilt k false) + Paper3.Cut.partition ell Γ (tilt k true) +
       Real.cosh (L*Γ)*Real.exp (-(p*a)*delta*ell^2/2) +
       Γ^2*w*(6*eta)*Real.cosh (L*Γ) + Γ*w*Real.sinh (L*Γ)*Real.exp (-(p*a)*(eta-w)*ell/2) at hq
  rw [two_sign_trace hk] at hq
  have ht := noJumpBound hk hell0.le Γ
  have hident : ell*Γ^2/k=Γ^2/(p*a*(1-delta)) := by
    dsimp [k]
    field_simp
  rw [hident] at ht
  let z := Γ^2/(p*a*(1-delta))
  let E₀ := Real.exp (-(p*(a*(1-delta)*L^2/4)))
  let E₁ := Real.cosh (L*Γ)*Real.exp (-(p*(a*delta*L^2/8)))
  let E₂ := Γ*Real.sinh (L*Γ)*Real.exp (-(p*(a*eta*L/8)))
  have hel2 : L^2/4≤ell^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hell) (show 0≤ell+L/2 by positivity)]
  have h₀ : Real.exp (-k*ell) ≤ E₀ := by
    apply Real.exp_le_exp.mpr
    dsimp [E₀,k]
    nlinarith [mul_le_mul_of_nonneg_left hel2 (show 0≤p*a*(1-delta) by positivity)]
  have h₁ : Real.cosh (L*Γ)*Real.exp (-(p*a)*delta*ell^2/2) ≤ E₁ := by
    apply mul_le_mul_of_nonneg_left _ (Real.cosh_pos _).le
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hel2 (show 0≤p*a*delta by positivity)]
  have hη : L*eta/4 ≤ ell*(eta-w) := by
    have hh := mul_le_mul hell (show eta/2≤eta-w by dsimp [w]; linarith) (show 0≤eta/2 by positivity) hell0.le
    nlinarith
  have hsn : 0≤Real.sinh (L*Γ) := Real.sinh_nonneg_iff.mpr (by positivity)
  have h₂ : Γ*w*Real.sinh (L*Γ)*Real.exp (-(p*a)*(eta-w)*ell/2) ≤ w*E₂ := by
    unfold E₂
    rw [show Γ*w*Real.sinh (L*Γ) = w*(Γ*Real.sinh (L*Γ)) by ring, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) hw0
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hη (show 0≤p*a by positivity)]
  have hwidth := mul_le_mul_of_nonneg_left hc hw0
  have henv : occMoment L Γ (p*a) B ≤ Real.exp z*(1+0)+(E₀+E₁+c*w) := by
    dsimp only [E₂,w] at hwidth
    simp only [add_zero,mul_one]
    dsimp only [E₂] at h₂
    change trace0 k Γ ell ≤ Real.exp z+Real.exp (-k*ell) at ht
    nlinarith
  have hc0 : 0≤c := le_trans (by positivity) hc
  have hlog := log_envelope hpos (show 0≤z by dsimp [z]; positivity)
    (show 0≤E₀+E₁+c*w by dsimp [E₀,E₁]; positivity) henv
  change _ ≤ z+E₀+E₁
  linarith

end Paper3.UnfrozenUpper
