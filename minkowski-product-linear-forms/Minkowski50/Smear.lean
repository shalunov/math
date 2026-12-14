module

public import Minkowski50.Project
public import Minkowski50.WaveProof
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

open MeasureTheory Real Metric Filter Topology Finset Matrix
open scoped RealInnerProductSpace ENNReal
noncomputable section
local instance m50SmearMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance m50SmearHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance m50SmearProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

open UnitAddTorus
namespace Inhomogeneous
variable {n : ℕ}
variable {d m : ℕ}

def smear (A : Mat d) (h : d ≤ n+3) (R : ℝ) (x : Tor d) :=
  ∫ y, Q A (x + soffset A h R y) ∂surface n

lemma cont_smear (A : Mat d) (h : d ≤ n+3) (R : ℝ) : Continuous (smear A h R) := by
  have hf : Continuous (Function.uncurry (fun (x : Tor d) (y : Sph (n+3)) =>
      Q A (x + soffset A h R y))) :=
    (cont_Q A).comp (continuous_fst.add ((cont_soffset _ _ _).comp continuous_snd))
  simpa [smear] using!
    continuous_parametric_integral_of_continuous (μ:=surface n) hf isCompact_univ

lemma sphere_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Sph (n+3) → E} (hf : Continuous f) : Integrable f (surface n) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma smear_zero {A : Mat d} (hA : A.det ≠ 0) (h : d ≤ n+3) (R : ℝ) :
    smear A h R 0 ≤ d*R^2/((n+3:ℕ):ℝ) := by
  have hi : Continuous (fun y => Q A (0+soffset A h R y)) :=
    (cont_Q A).comp (continuous_const.add (cont_soffset _ _ _))
  have hj : Continuous (fun y => squared (projS h R y)) := by
    unfold squared projS
    fun_prop
  rw [← projS_moment h R,smear]
  refine integral_mono (sphere_integrable hi) (sphere_integrable hj) ?_
  intro y
  change Q A (0+soffset A h R y) ≤ squared (projS h R y)
  rw [zero_add,soffset]
  exact (Q_le_sq _ _).trans (by
    rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA),one_mulVec])

def shat (A : Mat d) (h : d ≤ n+3) (R : ℝ) (k : Freq d) :=
  mFourierCoeff (fun x => (smear A h R x:ℂ)) k

lemma shat_character (A : Mat d) (h : d ≤ n+3) (R : ℝ) (k : Freq d) :
    shat A h R k = (∫ y, mFourier k (soffset A h R y) ∂surface n) * Qhat A k := by
  let f := fun (x : Tor d) (y : Sph (n+3)) =>
    mFourier (-k) x * (Q A (x + soffset A h R y):ℂ)
  have hf : Continuous (Function.uncurry f) :=
    ((mFourier (-k)).continuous.comp continuous_fst).mul
      ((cont_QC A).comp (continuous_fst.add ((cont_soffset _ _ _).comp continuous_snd)))
  have hi : Integrable (Function.uncurry f) ((μ d).prod (surface n)) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫ x, ∫ y, f x y ∂surface n ∂μ d := by
      apply integral_congr_ae
      filter_upwards with x
      simp only [smul_eq_mul,smear,f,integral_const_mul,integral_complex_ofReal]
    _ = ∫ y, ∫ x, f x y ∂μ d ∂surface n := integral_integral_swap hi
    _ = _ := by
      rw [← integral_mul_const]
      exact integral_congr_ae (Eventually.of_forall fun y =>
        coeff_shift (fun u => (Q A u:ℂ)) (soffset A h R y) k)

lemma shat_zero (A : Mat d) (h : d ≤ n+3) (R : ℝ) :
    shat A h R 0 = (M A:ℂ) := by
  rw [shat_character,Qhat_zero]
  simp [mFourier_zero]

lemma shat_eval (A : Mat d) (h : d ≤ 2*m+3) (R : ℝ) (k : Freq d)
    (hk : 0 < ‖freq A k‖) :
    shat A h R k = (fball m (2*π*R*‖freq A k‖):ℂ) * Qhat A k := by
  rw [shat_character,soffset_phase _ _ _ _ hk]

end Inhomogeneous
end
