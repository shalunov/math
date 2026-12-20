module

public import SKFockFourthWardMoment
public import SKFockCutoffThirdMoment

@[expose] public section

namespace SKFock

open MeasureTheory Set
open scoped BigOperators ENNReal

/-- Pass any common normalized ground-row moment cap to the genuine
Gibbs ground projection, including arbitrary finite degeneracy. -/
theorem actualGroundSpinMeasure_abs_moment_cap {I : Type*}
    (E : I → ℝ) (i₀ : I) (a : I → I → ℝ) [Finite (GroundLabels E i₀)]
    (hm : ∀ j, E i₀≤E j) (p : ℕ) (Q : ℝ)
    (hRows : ∀ i : GroundLabels E i₀, Summable (fun j => (E j-E i₀)^p*(a i.1 j)^2) ∧
      (∑' j, (E j-E i₀)^p*(a i.1 j)^2)≤Q) :
    (∫⁻ w, ENNReal.ofReal (|w|^p) ∂actualGroundSpinMeasure E i₀ a)≤ENNReal.ofReal Q := by
  classical
  let m (z : FullGroundTransitions E i₀) := (E z.2-E i₀)^p*(a z.1 z.2)^2
  let S := (mixtureScale E i₀)^2
  let := Fintype.ofFinite (GroundLabels E i₀)
  have hm0 (z : FullGroundTransitions E i₀) : 0≤m z :=
    mul_nonneg (pow_nonneg (sub_nonneg.mpr (hm z.2)) _) (sq_nonneg _)
  have hsum : Summable m := (summable_prod_of_nonneg hm0).mpr
    ⟨fun i => (hRows i).1,summable_of_hasFiniteSupport (Set.toFinite _)⟩
  have hMul (z : FullGroundTransitions E i₀) :
      ENNReal.ofReal (actualGroundSpinWeight E i₀ a z) * ENNReal.ofReal (|E z.2-E i₀|^p) =
      ENNReal.ofReal (S*m z) := by
    rw [← ENNReal.ofReal_mul (show 0≤actualGroundSpinWeight E i₀ a z from sq_nonneg _),
      abs_of_nonneg (sub_nonneg.mpr (hm z.2))]
    congr 1
    dsimp [actualGroundSpinWeight,S,m]
    ring
  have hIntegral : (∫⁻ w, ENNReal.ofReal (|w|^p) ∂actualGroundSpinMeasure E i₀ a) =
      ∑' z : FullGroundTransitions E i₀, ENNReal.ofReal (S*m z) := by
    unfold actualGroundSpinMeasure SKJointKMS.atoms
    rw [lintegral_sum_measure]
    apply tsum_congr
    intro z
    rw [lintegral_smul_measure,lintegral_dirac,smul_eq_mul]
    exact hMul z
  rw [hIntegral,← ENNReal.ofReal_tsum_of_nonneg (fun z => mul_nonneg (sq_nonneg _) (hm0 z))
    (hsum.mul_left S),tsum_mul_left,hsum.tsum_prod]
  apply ENNReal.ofReal_le_ofReal
  have hlen : (∑' _ : GroundLabels E i₀, Q)=groundMultiplicity E i₀*Q := by
    rw [groundMultiplicity,tsum_fintype,Nat.card_eq_fintype_card]
    simp
  refine (mul_le_mul_of_nonneg_left
    (Summable.tsum_le_tsum (fun i => (hRows i).2) (summable_of_hasFiniteSupport (Set.toFinite _))
      (summable_of_hasFiniteSupport (Set.toFinite _))) (sq_nonneg _)).trans_eq ?_
  rw [hlen,mixtureScale_sq,←mul_assoc,inv_mul_cancel₀ (groundMultiplicity_pos E i₀).ne',one_mul]

theorem cutoff_oscillator_total_sq_le_mass (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℕ) :
    (∑ l,(oscillatorCoupling μ n l)^2)≤μ.real univ := by
  have h : (∑ l,(oscillatorCoupling μ n l)^2)=bareTime μ n 0 := by
    unfold bareTime oscillatorCoupling
    apply Finset.sum_congr rfl
    intro l _
    rw [Real.sq_sqrt (show 0≤cutoffWeight μ n l from measureReal_nonneg)]
    simp [Transfer.free]
  rw [h,bareTime_eq_integral]
  simp only [Transfer.free,abs_zero,mul_zero,Real.exp_zero]
  rw [integral_indicator (cutoffActive_measurable n),setIntegral_const,smul_eq_mul,mul_one]
  exact measureReal_mono (subset_univ _)

theorem cutoff_oscillator_inverse_sq_le_mass (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hpos : ∀ᵐ w ∂μ,0<w) (hχ : Integrable (fun w => 2/w) μ) (n : ℕ) :
    2*(∑ l,(oscillatorCoupling μ n l)^2/cutoffGrid n l)≤∫ w, 2/w ∂μ := by
  have hS := (original_bare_cutoff_axis μ hpos hχ 0 le_rfl).2 n
  convert hS using 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  unfold oscillatorCoupling
  field_simp [(cutoffGrid_pos n l).ne']; ring

/-- Literal physical finite oscillator Gibbs-ground spin law admits a
uniform fourth moment under finite input susceptibility and unit bare mass.
Unlike the exact fifth source inequality, no polynomial marked Feynman–Kac
input is required. -/
theorem CutoffGround.gibbsMixLaw_fourth_cutoff_cap {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hpos : ∀ᵐ w ∂μ,0<w) (hχ : Integrable (fun w => 2/w) μ) (hMass : μ.real univ≤1)
    {Γ : ℝ} {n : ℕ} (b : CutoffGround μ Γ n) :
    (∫⁻ w, ENNReal.ofReal (|w|^4) ∂b.gibbsMixLaw) ≤
      ENNReal.ofReal (32*Γ^2*(Γ^2+(∫ w,2/w ∂μ)^2+2)) := by
  have hG := original_gibbs_summable (cutoffGrid n) (cutoffGrid_pos n) Γ (oscillatorCoupling μ n)
    b.basis b.energy (fun i => ⟨b.vec i,b.vec_exact i,b.eigen i⟩) 1 zero_lt_one
  have hG' : Summable (fun i => Real.exp (-b.energy i)) := by simpa only [neg_one_mul] using hG
  have := groundLabels_finite b.energy b.i₀ hG'
  let Q := 32*Γ^2*(Γ^2+4*(∑ l,(oscillatorCoupling μ n l)^2/cutoffGrid n l)^2+
    2*(∑ l,(oscillatorCoupling μ n l)^2))
  have hRow (i : GroundLabels b.energy b.i₀) :
      Summable (fun j => (b.energy j-b.energy b.i₀)^4*
        (fockEntry (cutoffGrid n) (cutoffGrid_pos n) b.basis b.vec none i.1 j)^2) ∧
      (∑' j, (b.energy j-b.energy b.i₀)^4*
        (fockEntry (cutoffGrid n) (cutoffGrid_pos n) b.basis b.vec none i.1 j)^2)≤Q := by
    have hm (j : b.I) : b.energy i.1≤b.energy j := i.property.le.trans (b.minimizing j)
    simpa only [Q, ←i.property] using original_ground_spin_fourth_cap (cutoffGrid n) (cutoffGrid_pos n) Γ
      (oscillatorCoupling μ n) b.basis b.energy b.vec b.vec_exact b.eigen i.1 hm
  refine (actualGroundSpinMeasure_abs_moment_cap b.energy b.i₀ _ b.minimizing 4 Q hRow).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hA := (cutoff_oscillator_total_sq_le_mass μ n).trans hMass
  have hS := cutoff_oscillator_inverse_sq_le_mass μ hpos hχ n
  have hS0 : 0≤2*∑ l,(oscillatorCoupling μ n l)^2/cutoffGrid n l := by
    apply mul_nonneg (by norm_num)
    exact Finset.sum_nonneg (fun j _ => div_nonneg (sq_nonneg _) (cutoffGrid_pos n j).le)
  have hS2 := pow_le_pow_left₀ hS0 hS 2
  dsimp only [Q]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  nlinarith

end SKFock

#print axioms SKFock.actualGroundSpinMeasure_abs_moment_cap
#print axioms SKFock.CutoffGround.gibbsMixLaw_fourth_cutoff_cap
