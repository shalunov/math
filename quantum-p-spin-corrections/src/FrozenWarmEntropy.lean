module

public import FrozenWarmLoss

@[expose] public section

noncomputable section
open Filter MeasureTheory Finset Set
open scoped ENNReal Classical Topology

namespace Paper3.FrozenShort
open Paper3.UnfrozenUpper

theorem gibbs_asym_penalty {L Γ p lam : ℝ} (hL : 0<L) (hΓ : 0≤Γ)
    (hp : 0≤p) (hlam : L/2≤lam) (B : Set ℝ)
    (density : Paper3.Loop → ℝ) (ν : Measure Paper3.Loop)
    (hd0 : ∀ w, 0≤density w)
    (hdi : Integrable density (Paper3.bare L Γ))
    (hdnorm : (∫ w, density w ∂Paper3.bare L Γ)=1)
    (hde : Integrable (fun w => density w*Real.log (density w)) (Paper3.bare L Γ))
    (he : ∀ h : Paper3.Loop → ℝ, (∫ w, h w ∂ν)=∫ w,density w*h w ∂Paper3.bare L Γ) :
    -logEntropy (Paper3.bare L Γ) density -
       p*(∫ w, minorOcc L (Icc 0 L\B) w*(lam-minorOcc L (Icc 0 L\B) w) ∂ν) ≤
      Real.log (asymMoment L Γ p lam B) := by
  let C := Icc (0:ℝ) L \ B
  let x := minorOcc L C
  let R (w : Paper3.Loop) := p*(x w*(lam-x w))
  let m := Paper3.bare L Γ
  have hm : Measurable x := minorOcc_meas L C
  have hRm : Measurable R := measurable_const.mul (hm.mul (measurable_const.sub hm))
  have hRb (w : Paper3.Loop) : 0≤R w ∧ R w≤p*(L/2)*lam := by
    have hx := minorOcc_half hL.le (C:=C) (L:=L) sdiff_subset w
    have hpos : 0≤lam-x w := sub_nonneg.mpr (hx.2.trans hlam)
    have hmax : x w*(lam-x w)≤(L/2)*lam :=
      mul_le_mul hx.2 (by linarith [hx.1]) hpos (by linarith)
    unfold R
    exact ⟨mul_nonneg hp (mul_nonneg hx.1 hpos),by nlinarith [mul_le_mul_of_nonneg_left hmax hp]⟩
  have hi : Integrable (fun w => density w*R w) m :=
    hdi.mul_bdd hRm.aestronglyMeasurable (ae_of_all _ (fun w => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hRb w).1]; exact (hRb w).2))
  have hexp : Integrable (fun w => Real.exp (-R w)) m := by
    simpa only [R,x,neg_mul,mul_assoc] using asymMoment_int hL.le hΓ hp hlam B
  have hident : (∫ w, Real.exp (-R w) ∂m)=asymMoment L Γ p lam B := by
    unfold asymMoment
    simp [R,x,C,m,neg_mul,mul_assoc]
  have hz : 0<∫ w, Real.exp (-R w) ∂m := by
    rw [hident]
    exact zero_lt_one.trans_le (asymMoment_lower hL hΓ hp hlam B)
  have hh := finite_gibbs (ae_of_all _ hd0) hdi hdnorm hde hi hexp hz
  rw [hident,← he R] at hh
  change -logEntropy m density - p*(∫ w,x w*(lam-x w) ∂ν) ≤ _
  simpa only [R,integral_const_mul] using hh

theorem finite_entropy_step {L Γ θ τ lam : ℝ} (hL : 0<L) (hΓ : 0≤Γ)
    (hθ : 0<θ) (hθ' : θ≤1) (ht : 0≤τ) (hlam : L/2≤lam)
    {p : ℕ} (hp : 0<p) (ν : Measure Paper3.Loop) [IsProbabilityMeasure ν]
    (hα : actProb ν≤1/2) (density : Paper3.Loop → ℝ)
    (hd0 : ∀ w, 0≤density w)
    (hdi : Integrable density (Paper3.bare L Γ))
    (hdnorm : (∫ w,density w ∂Paper3.bare L Γ)=1)
    (hde : Integrable (fun w=>density w*Real.log (density w)) (Paper3.bare L Γ))
    (he : ∀ h : Paper3.Loop → ℝ, (∫ w,h w ∂ν)=∫ w,density w*h w ∂Paper3.bare L Γ)
    (hw : volume.real (deleteClock L p τ ν)≤θ*L/2)
    (hcoef : lam≤(θ*L-2*volume.real (deleteClock L p τ ν))*(1-4*τ)-(p:ℝ)*keptMean L p τ ν) :
    frozenScore L Γ p θ ν density ≤
      Real.log (asymMoment L Γ p lam (deleteClock L p τ ν)) -
        warmCharge L θ τ * volume.real (deleteClock L p τ ν) := by
  have hlam_loss := exact_lambda_loss hL hθ hθ' ht hp ν hα hw (by linarith) hcoef
  dsimp only at hlam_loss
  have hG := gibbs_asym_penalty hL hΓ (Nat.cast_nonneg p) hlam (deleteClock L p τ ν)
    density ν hd0 hdi hdnorm hde he
  unfold frozenScore
  linarith

end Paper3.FrozenShort
#print axioms Paper3.FrozenShort.finite_entropy_step
