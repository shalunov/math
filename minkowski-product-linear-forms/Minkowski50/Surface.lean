module

public import Minkowski50.SpecEnergy
public import Minkowski50.SphereSlice
public import Minkowski50.WavePair
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

open MeasureTheory Real Metric Filter Topology Finset Matrix
open scoped RealInnerProductSpace ENNReal
noncomputable section
local instance m50SurfaceMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance m50SurfaceHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance m50SurfaceProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

open UnitAddTorus
namespace Inhomogeneous
variable {n : ℕ}

def surface (n : ℕ) : Measure (Sph (n+3)) :=
  (area (n+3) Set.univ)⁻¹ • area (n+3)

lemma area_pos (n : ℕ) : 0 < (area (n+3)).real Set.univ := by
  rw [area_total (by omega)]
  exact mul_pos (by positivity) (ballV_pos _)

instance prob_surface (n : ℕ) : IsProbabilityMeasure (surface n) := by
  constructor
  rw [surface,Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel _ (measure_ne_top _ _)]
  intro h
  have hp := area_pos n
  rw [measureReal_def,h,ENNReal.toReal_zero] at hp
  exact hp.false

lemma surface_formula {v : Euc (n+3)} (hv : ‖v‖ = 1)
    {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ y : Sph (n+3), f ⟪v,(y:Euc (n+3))⟫ ∂surface n) =
    ((area (n+3)).real Set.univ)⁻¹ * (band n * ∫ t in (-1:ℝ)..1, f t * latit t^n) := by
  rw [surface,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,
    measureReal_def,sphere_slice hv hf]

lemma surface_sq (i : Fin (n+3)) :
    (∫ y : Sph (n+3), ((y:Euc (n+3)) i)^2 ∂surface n) = (((n+3:ℕ):ℝ))⁻¹ := by
  let I := fun j : Fin (n+3) => ∫ y : Sph (n+3), ((y:Euc (n+3)) j)^2 ∂surface n
  have he : ∀ j, I j = ((area (n+3)).real Set.univ)⁻¹ *
      (band n * ∫ t in (-1:ℝ)..1, t^2 * latit t^n) := by
    intro j
    have hp : ‖(EuclideanSpace.single j 1 : Euc (n+3))‖ = 1 := by simp
    simpa only [EuclideanSpace.inner_single_left,starRingEnd_apply,star_trivial,one_mul,I]
      using! surface_formula hp (show Continuous (fun t : ℝ => t^2) by fun_prop)
  have ht : (∑ j, I j) = 1 := by
    have hi : ∀ j ∈ (univ : Finset (Fin (n+3))),
        Integrable (fun y : Sph (n+3) => ((y:Euc (n+3)) j)^2) (surface n) :=
      fun j _ => (show Continuous _ by fun_prop).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    unfold I
    rw [← integral_finsetSum _ hi]
    simp_rw [← EuclideanSpace.real_norm_sq_eq,normS]
    simp
  rw [show (∑ j, I j) = ∑ _ : Fin (n+3), I i from
     sum_congr rfl (fun j _ => (he j).trans (he i).symm),sum_const,card_univ,
     Fintype.card_fin,nsmul_eq_mul] at ht
  change I i = _
  exact (eq_inv_of_mul_eq_one_right ht)

lemma latit_sq_inside {t : ℝ} (h : t ∈ Set.uIcc (-1:ℝ) 1) :
    latit t^2 = 1-t^2 := by
  rw [Set.uIcc_of_le (by norm_num)] at h
  exact sq_sqrt (by nlinarith [h.1,h.2])

lemma surface_cos {v : Euc (2*n+3)} (hv : ‖v‖ = 1) (x : ℝ) :
    (∫ y : Sph (2*n+3), cos (x*⟪v,(y:Euc (2*n+3))⟫) ∂surface (2*n)) = fball n x := by
  have hn : (area (2*n+3)).real Set.univ = band (2*n)*wI n 0 := by
    have h := sphere_slice hv (continuous_const (y:=(1:ℝ)))
    rw [integral_const,smul_eq_mul,mul_one] at h
    rw [h,wI]
    congr 1
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    simp [pow_mul,latit_sq_inside ht,iFun]
  rw [surface_formula hv (show Continuous (fun t => cos (x*t)) by fun_prop),hn,
    show (∫ t in (-1:ℝ)..1, cos (x*t)*latit t^(2*n)) = wI n x from
      intervalIntegral.integral_congr fun t ht => by rw [pow_mul,latit_sq_inside ht,iFun,mul_comm]]
  have h := band_pos (2*n)
  unfold fball
  have h0 := wI_pos n
  field_simp

lemma surface_sin {v : Euc (n+3)} (hv : ‖v‖ = 1) (x : ℝ) :
    (∫ y : Sph (n+3), sin (x*⟪v,(y:Euc (n+3))⟫) ∂surface n) = 0 := by
  rw [surface_formula hv (show Continuous (fun t => sin (x*t)) by fun_prop)]
  have h := intervalIntegral.integral_comp_neg (a:=-1) (b:=1)
    (fun t : ℝ => sin (x*t)*latit t^n)
  simp only [mul_neg,sin_neg,latit,neg_sq,neg_mul,intervalIntegral.integral_neg,neg_neg] at h
  have he : (∫ t in (-1:ℝ)..1, sin (x*t)*latit t^n) = 0 := by
    unfold latit
    linarith
  rw [he,mul_zero,mul_zero]

lemma surface_phase {v : Euc (2*n+3)} (hv : ‖v‖ = 1) (x : ℝ) :
    (∫ y : Sph (2*n+3), phase (x*⟪v,(y:Euc (2*n+3))⟫) ∂surface (2*n)) =
      (fball n x : ℂ) := by
  have hi : Integrable (fun y : Sph (2*n+3) => phase (x*⟪v,(y:Euc (2*n+3))⟫)) (surface (2*n)) :=
    (show Continuous _ by unfold phase; fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  apply Complex.ext
  · rw [← RCLike.re_to_complex, ← integral_re hi,Complex.ofReal_re]
    simpa only [phase,RCLike.re_to_complex,Complex.exp_ofReal_mul_I_re] using surface_cos hv x
  · rw [← RCLike.im_to_complex, ← integral_im hi,Complex.ofReal_im]
    simpa only [phase,RCLike.im_to_complex,Complex.exp_ofReal_mul_I_im] using surface_sin hv x

end Inhomogeneous
end
