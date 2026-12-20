module
public import SKNativeDeficitProperMoments
public import SKNativeDeficitSchurJensen
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Classical
namespace SKCold.Deficit

def weightSq (w : ℝ) : ℝ≥0 := ⟨w^2,sq_nonneg _⟩
def properWeight (σ : Measure ℝ) : Measure ℝ := σ.withDensity (fun w=>weightSq w)
def squaredFrequency (w : ℝ) : ℝ := w^2

private theorem weightSq_measurable : Measurable weightSq := by
  have h : weightSq=(fun w : ℝ=>Real.toNNReal (w^2)) := by
    funext w
    exact (Real.toNNReal_of_nonneg (sq_nonneg w)).symm
  rw [h]
  exact (measurable_id.pow_const 2).real_toNNReal

theorem properWeight_integral (σ : Measure ℝ) (f : ℝ→ℝ) :
    (∫ w,f w ∂properWeight σ)=∫ w,w^2*f w ∂σ :=
  integral_withDensity_eq_integral_smul weightSq_measurable f

theorem properWeight_integrable_iff (σ : Measure ℝ) (f : ℝ→ℝ) :
    Integrable f (properWeight σ) ↔ Integrable (fun w=>w^2*f w) σ :=
  integrable_withDensity_iff_integrable_smul weightSq_measurable

theorem properWeight_finite (σ : Measure ℝ) (hi : Integrable (fun w : ℝ=>|w|^2) σ) :
    IsFiniteMeasure (properWeight σ) := by
  have h : Integrable (fun w : ℝ=>w^2) σ := by simpa only [sq_abs] using hi
  have hh := isFiniteMeasure_withDensity_ofReal h.2
  have he : (fun w : ℝ=>(weightSq w:ℝ≥0∞))=(fun w=>ENNReal.ofReal (w^2)) := by
    funext w
    exact (ENNReal.ofReal_eq_coe_nnreal (sq_nonneg w)).symm
  simpa only [properWeight,he] using hh

/-- Concrete frequency-density proper measure supplies every premise of
the direct Stieltjes variational proof. The effective squared-frequency
pushforward is implicit in its measured observable. -/
theorem proper_weighted_jensen {μ σ : Measure ℝ} [IsFiniteMeasure σ]
    (hp : ∀ᵐ w ∂μ,0<w) (hs : ∀ᵐ w ∂σ,0<w)
    (h1 : Integrable (fun w : ℝ=>|w|^1) μ)
    (h3 : Integrable (fun w : ℝ=>|w|^3) μ)
    (h5 : Integrable (fun w : ℝ=>|w|^5) μ)
    (hP : ∀ z : ℝ,0≤z → (∫ w,w^2/(w^2+z) ∂σ)=axis μ z/(1+(axis μ z)^2))
    (hM : 0<2*moment μ 1) (hk : 0<2*moment μ 3-2*(2*moment μ 1)^2)
    {z : ℝ} (hz : 0<z) :
    let M := 2*moment μ 1
    let N := 2*moment μ 3
    let P := 2*moment μ 5
    let k := N/M^2-2
    let L := P/M^2-M-N^2/M^3
    let h := (axis μ z/(1+(axis μ z)^2))⁻¹-2-z/M
    0≤L ∧ k*z/(z+L/k)≤h ∧ h≤k := by
  dsimp only
  let M := 2*moment μ 1
  let N := 2*moment μ 3
  let P := 2*moment μ 5
  let R := P-M^3
  let ν := properWeight σ
  let t := squaredFrequency
  obtain ⟨hi₂,he₂,hi₄,he₄,hi₆,he₆⟩ :=
    proper_moments_from_physical hp h1 h3 h5 (fun z hz=>hP z hz.le)
  let _ : IsFiniteMeasure ν := properWeight_finite σ hi₂
  have ht : ∀ᵐ w ∂ν,0<t w :=
    (withDensity_absolutelyContinuous σ _).ae_le (hs.mono fun w hw=>sq_pos_of_pos hw)
  have htm : Measurable t := measurable_id.pow_const 2
  have htime : Integrable t ν := by
    apply (properWeight_integrable_iff σ t).mpr
    have he (w : ℝ) : w^2*t w=|w|^4 := by unfold t squaredFrequency; rw [show (4:ℕ)=2+2 by decide,pow_add,sq_abs]
    simpa only [he] using hi₄
  have htime₂ : Integrable (fun w=>t w^2) ν := by
    apply (properWeight_integrable_iff σ _).mpr
    have he (w : ℝ) : w^2*t w^2=|w|^6 := by
      unfold t squaredFrequency
      rw [show (6:ℕ)=2+(2+2) by decide,pow_add,pow_add,sq_abs]
      ring
    simpa only [he] using hi₆
  have hInv : Integrable (fun w=>1/t w) ν := by
    apply (properWeight_integrable_iff σ _).mpr
    refine (integrable_const 1).congr (hs.mono fun w hw=>?_)
    change (1:ℝ)=w^2*(1/w^2)
    field_simp [(sq_pos_of_pos hw).ne']
  have hmass : ν.real univ=M := by
    rw [←mul_one (ν.real univ),←smul_eq_mul,←integral_const,properWeight_integral]
    simpa only [mul_one,M,moment,sq_abs] using he₂
  have hN : (∫ w,t w ∂ν)=N := by
    rw [properWeight_integral]
    unfold t squaredFrequency
    have he (w : ℝ) : w^2*w^2=|w|^4 :=
      by rw [show (4:ℕ)=2+2 by decide,pow_add,sq_abs]
    exact (integral_congr_ae (Eventually.of_forall he)).trans he₄
  have hR : (∫ w,t w^2 ∂ν)=R := by
    rw [properWeight_integral]
    unfold t squaredFrequency
    have he (w : ℝ) : w^2*(w^2)^2=|w|^6 := by
      rw [show (6:ℕ)=2+(2+2) by decide,pow_add,pow_add,sq_abs]
      ring
    exact (integral_congr_ae (Eventually.of_forall he)).trans he₆
  have hSchur (x : ℝ) (hx : 0≤x) :
      stieltjes ν t x=axis μ x/(1+(axis μ x)^2) := by
    unfold stieltjes ν
    rw [properWeight_integral,←hP x hx]
    apply integral_congr_ae
    refine Eventually.of_forall fun w=>?_
    change w^2*(1/(x+w^2))=w^2/(w^2+x)
    rw [mul_one_div,add_comm]
  have hSt : stieltjes ν t 0≤1/2 := by
    rw [hSchur 0 le_rfl,div_le_iff₀ (show 0<1+(axis μ 0)^2 by positivity)]
    nlinarith only [sq_nonneg (axis μ 0-1)]
  obtain ⟨hL,hlo,hup⟩ :=
    stieltjes_reciprocal_jensen ν t htm ht htime htime₂ hInv hSt hmass hM hN hR hk hz
  rw [hSchur z hz.le] at hlo hup
  have hMa : 0<M^2 := sq_pos_of_pos hM
  have hκ : N/M^2-2=(N-2*M^2)/M^2 := by
    rw [sub_div,mul_div_cancel_right₀ _ hMa.ne']
  have hL' : P/M^2-M-N^2/M^3=(R-N^2/M)/M^2 := by
    have he : M^3/M^2=M := by
      rw [pow_succ']
      exact mul_div_cancel_right₀ M (sq_pos_of_pos hM).ne'
    have hp : M*M^2=M^3 := by ring
    unfold R
    rw [sub_div,sub_div,div_div,hp,he]
  change 0≤P/M^2-M-N^2/M^3 ∧
    (N/M^2-2)*z/(z+(P/M^2-M-N^2/M^3)/(N/M^2-2))≤_ ∧ _≤N/M^2-2
  rw [hκ,hL',div_div_div_cancel_right₀ hMa.ne']
  refine ⟨div_nonneg hL hMa.le,?_,(le_div_iff₀ hMa).mpr ?_⟩
  · let D := z+(R-N^2/M)/(N-2*M^2)
    have he : ((N-2*M^2)/M^2)*z/D=((N-2*M^2)*z/D)/M^2 := by ring
    change ((N-2*M^2)/M^2)*z/D≤_
    rw [he]
    exact (div_le_iff₀ hMa).mpr (by simpa only [mul_comm] using hlo)
  · rwa [mul_comm]

end SKCold.Deficit
end
#print axioms SKCold.Deficit.properWeight_finite
#print axioms SKCold.Deficit.proper_weighted_jensen
