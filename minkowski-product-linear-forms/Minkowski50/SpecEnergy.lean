module

public import Minkowski50.Freq
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

open MeasureTheory Real Metric Filter Topology Finset Matrix
open scoped RealInnerProductSpace ENNReal
noncomputable section
local instance m50SpecEnergyMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance m50SpecEnergyHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance m50SpecEnergyProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

open UnitAddTorus
namespace Inhomogeneous
variable {n : ℕ}

def Qhat (A : Mat n) : Freq n → ℂ := mFourierCoeff (fun x => (Q A x:ℂ))

lemma cont_QC (A : Mat n) : Continuous (fun x => (Q A x:ℂ)) :=
  Complex.continuous_ofReal.comp (cont_Q A)

lemma Qhat_zero (A : Mat n) : Qhat A 0 = (M A:ℂ) := by
  unfold Qhat mFourierCoeff M μ
  simp [mFourier_zero,integral_complex_ofReal]

lemma parseval_le (f : Tor n → ℝ) (hf : Continuous f) (S : Finset (Freq n)) :
    ∑ k ∈ S, ‖mFourierCoeff (fun y => (f y:ℂ)) k‖ ^ 2 ≤ ∫ y, f y ^ 2 ∂μ n := by
  let g : C(Tor n,ℂ) := ⟨_,Complex.continuous_ofReal.comp hf⟩
  have hp := hasSum_sq_mFourierCoeff (g.toLp 2 volume ℂ)
  simp only [mFourierCoeff_toLp] at hp
  refine (hp.summable.sum_le_tsum S (fun _ _ => sq_nonneg _)).trans ?_
  rw [hp.tsum_eq]
  refine le_of_eq (integral_congr_ae ?_)
  filter_upwards [g.coeFn_toLp (p:=2) (𝕜:=ℂ) (μ n)] with y hy
  unfold μ at hy
  rw [hy]
  change ‖(f y:ℂ)‖^2 = _
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]

def wedge (x h : ℝ) : ℂ := (phase (x*h)-1)/(h:ℂ)

lemma slope_character (A : Mat n) (i : Fin n) (h : ℝ) (k : Freq n) :
    mFourierCoeff (fun y => (slopeQ A i h y:ℂ)) k =
      wedge (2*π*freq A k i) h * Qhat A k := by
  let t := shift A i h
  let f := fun y => (Q A y:ℂ)
  let g := fun y => mFourier (-k) y * f y
  let b := fun y => mFourier (-k) y * f (y+t)
  have hi : Integrable b (μ n) := hm_integral ((mFourier (-k)).continuous.mul
    ((cont_QC A).comp (continuous_id.add continuous_const)))
  have hj : Integrable g (μ n) := hm_integral ((mFourier (-k)).continuous.mul (cont_QC A))
  have he : (∫ y, b y ∂μ n) = phase (2*π*freq A k i*h) * Qhat A k := by
    rw [← character_shift]
    exact coeff_shift f t k
  calc
    _ = ∫ y, (h:ℂ)⁻¹ * (b y-g y) ∂μ n := by
      refine integral_congr_ae (Eventually.of_forall (fun y => ?_))
      simp only [slopeQ,smul_eq_mul,b,g,f,t,Complex.ofReal_div,Complex.ofReal_sub]
      ring
    _ = _ := by
      rw [integral_const_mul,integral_sub hi hj,he]
      change _ * (_ - Qhat A k) = _
      unfold wedge
      ring

lemma slope_parseval {A : Mat n} (hA : A.det ≠ 0) (S : Finset (Freq n)) {h : ℝ}
    (hh : 0 < h) : ∑ k ∈ S, ∑ i, ‖wedge (2*π*freq A k i) h * Qhat A k‖ ^ 2 ≤
    (4+2*h)*M A+n*(2*h+2*h^2) := by
  rw [sum_comm]
  refine le_trans ?_ (difference_energy hA hh)
  refine sum_le_sum (fun i _ => ?_)
  simpa only [slope_character] using parseval_le _ (cont_slopeQ A i h) S

lemma wedge_limit (x : ℝ) : Tendsto (wedge x) (𝓝[>] (0:ℝ)) (𝓝 ((x:ℂ)*Complex.I)) := by
  have hd : HasDerivAt (fun h : ℝ => phase (x*h)) ((x:ℂ)*Complex.I) 0 := by
    have hb : HasDerivAt (fun h : ℝ => (h:ℂ)) 1 0 := by
      simpa using! Complex.ofRealCLM.hasDerivAt (x:=(0:ℝ))
    simpa [phase] using ((hb.const_mul (x:ℂ)).mul_const Complex.I).cexp
  have ht := hd.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE _)
  unfold wedge
  simpa [phase,Complex.real_smul,div_eq_mul_inv,mul_comm] using! ht

theorem sobolev {A : Mat n} (hA : A.det ≠ 0) (S : Finset (Freq n)) :
    ∑ k ∈ S, π^2 * ‖freq A k‖^2 * ‖Qhat A k‖^2 ≤ M A := by
  have hl : Tendsto (fun h => ∑ k ∈ S, ∑ i, ‖wedge (2*π*freq A k i) h * Qhat A k‖^2)
      (𝓝[>] (0:ℝ)) (𝓝 (∑ k ∈ S, ∑ i, (2*π*freq A k i)^2 * ‖Qhat A k‖^2)) := by
    refine tendsto_finsetSum _ (fun k _ => tendsto_finsetSum _ (fun i _ => ?_))
    have h := ((wedge_limit (2*π*freq A k i)).mul_const (Qhat A k)).norm.pow 2
    simpa only [norm_mul,mul_pow,Complex.norm_real,Complex.norm_I,Real.norm_eq_abs,sq_abs,
      mul_one,one_pow] using h
  have hr : Tendsto (fun h : ℝ => (4+2*h)*M A+n*(2*h+2*h^2)) (𝓝[>] 0) (𝓝 (4*M A)) := by
    simpa using (show Continuous (fun h : ℝ => (4+2*h)*M A+n*(2*h+2*h^2)) by fun_prop).continuousWithinAt
      (x:=(0:ℝ)) (s:=Set.Ioi 0) |>.tendsto
  have h := le_of_tendsto_of_tendsto hl hr (by
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact slope_parseval hA S hh)
  apply (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<4)).mp
  refine le_trans (le_of_eq ?_) h
  rw [Finset.mul_sum]
  refine sum_congr rfl (fun k _ => ?_)
  rw [EuclideanSpace.real_norm_sq_eq,Finset.mul_sum,Finset.sum_mul,Finset.mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)

end Inhomogeneous
end
