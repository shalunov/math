module

public import SKMehlerOperator
public import SKMehlerCoherentLadder
public import Mathlib.MeasureTheory.Group.Measure

@[expose] public section


noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal

namespace SK.PhysicalRenewal.Mehl

theorem spatialTranslate_mPreserving (d : ℝ) :
    MeasurePreserving (fun x : ℝ => x-d) volume volume := by
  simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure ℝ) (-d)

/-- True Lebesgue spatial translation, as a Hilbert isometry. -/
def spatialTranslate (d : ℝ) : PhysicalL2 →ₗᵢ[ℝ] PhysicalL2 :=
  let h : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
  Lp.compMeasurePreservingₗᵢ ℝ (fun x : ℝ => x-d) (spatialTranslate_mPreserving d)

theorem spatialTranslate_ae (d : ℝ) (u : PhysicalL2) :
    spatialTranslate d u =ᵐ[volume] fun x => u (x-d) :=
  Lp.coeFn_compMeasurePreserving u (spatialTranslate_mPreserving d)

/-- Actual driven continuum heat flow at positive time: translate the
oscillator center and retain the physical energy-offset scalar. -/
def drivenHeatOp {Ω t : ℝ} (hΩ : 0<Ω) (ht : 0<t) (f : ℝ) :
    PhysicalL2 →L[ℝ] PhysicalL2 :=
  let d := center Ω f
  Real.exp (t*f^2/(2*Ω^2)) • (spatialTranslate d).toContinuousLinearMap.comp
    ((scalarHeatOp hΩ ht).comp (spatialTranslate (-d)).toContinuousLinearMap)

/-- The bounded driven operator has the original physical shifted Lebesgue
kernel, with actual coordinate translations, not just a matching spectrum. -/
theorem drivenHeatOp_ae {Ω t : ℝ} (hΩ : 0<Ω) (ht : 0<t) (f : ℝ) (u : PhysicalL2) :
    drivenHeatOp hΩ ht f u =ᵐ[volume] fun x => ∫ y, drivenKernel Ω t f x y * u y := by
  let d := center Ω f
  let r := Real.exp (t*f^2/(2*Ω^2))
  let v := spatialTranslate (-d) u
  let w := scalarHeatOp hΩ ht v
  have hv := spatialTranslate_ae (-d) u
  have hw := (spatialTranslate_mPreserving d).quasiMeasurePreserving.ae_eq_comp
    (scalarHeatOp_ae hΩ ht v)
  have hsp := spatialTranslate_ae d w
  have hrs := Lp.coeFn_smul r (spatialTranslate d w)
  have hvt : heatAction Ω t v = heatAction Ω t (fun y => u (y+d)) := by
    apply heatAction_congr
    filter_upwards [hv] with x hx
    simpa only [sub_neg_eq_add] using hx
  have hc (x : ℝ) : (∫ y, drivenKernel Ω t f x y * u y) =
      r * heatAction Ω t (fun y => u (y+d)) (x-d) := by
    let H (y : ℝ) := kernel Ω t (x-d) (y-d) * u y
    have hh := integral_sub_right_eq_self (μ:=volume) H (-d)
    have hH (y : ℝ) : H (y-(-d)) = kernel Ω t (x-d) y * u (y+d) := by
      unfold H
      rw [sub_neg_eq_add,add_sub_cancel_right]
    simp_rw [hH] at hh
    unfold drivenKernel heatAction
    change (∫ y, r * kernel Ω t (x-d) (y-d) * u y) = _
    simp_rw [mul_assoc,integral_const_mul]
    rw [hh]
  change (r • spatialTranslate d w : PhysicalL2) =ᵐ[volume] _
  filter_upwards [hrs,hsp,hw] with x h1 h2 h3
  rw [h1]
  change r * spatialTranslate d w x = _
  rw [h2]
  change w (x-d) = heatAction Ω t v (x-d) at h3
  rw [h3,hvt,hc]

/-- Exact driven operator action in the concrete Hilbert space. -/
theorem drivenHeatOp_coherent {Ω t : ℝ} (hΩ : 0<Ω) (ht : 0<t) (f z : ℝ) :
    drivenHeatOp hΩ ht f (coherentLp Ω hΩ z) =
      Real.exp (t*f^2/(2*Ω^2) - Ω*t/2 +
        Ω * center Ω f*(1-Real.exp (-(Ω*t)))*(z-center Ω f)/2) •
      coherentLp Ω hΩ (Real.exp (-(Ω*t))*(z-center Ω f)+center Ω f) := by
  let A := Real.exp (t*f^2/(2*Ω^2) - Ω*t/2 +
        Ω * center Ω f*(1-Real.exp (-(Ω*t)))*(z-center Ω f)/2)
  let z' := Real.exp (-(Ω*t))*(z-center Ω f)+center Ω f
  have h1 := drivenHeatOp_ae hΩ ht f (coherentLp Ω hΩ z)
  have h2 := (Lp.coeFn_smul A (coherentLp Ω hΩ z')).trans
    ((coherentLp_ae Ω hΩ z').const_smul A)
  have h3 (x : ℝ) : (∫ y, drivenKernel Ω t f x y * coherentLp Ω hΩ z y) =
      ∫ y, drivenKernel Ω t f x y * coherentTest Ω z y := by
    apply integral_congr_ae
    filter_upwards [coherentLp_ae Ω hΩ z] with y hy
    rw [hy]
  apply Lp.ext
  filter_upwards [h1,h2] with x hx hy
  change drivenHeatOp hΩ ht f (coherentLp Ω hΩ z) x = (A • coherentLp Ω hΩ z' : PhysicalL2) x
  rw [hx,hy,h3]
  exact drivenKernel_coherent hΩ ht f x z

#print axioms drivenHeatOp_ae
#print axioms drivenHeatOp_coherent

end SK.PhysicalRenewal.Mehl
