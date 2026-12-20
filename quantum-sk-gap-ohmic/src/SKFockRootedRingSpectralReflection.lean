module

public import SKFockPhysicalSpinTrace
public import SKOriginalCommonRatePRing
public import SKColdPhysicalCyclicReflection

@[expose] public section


noncomputable section

namespace SK.PhysicalRenewal.Mehl

open Set MeasureTheory Filter Marked SKFock
open scoped BigOperators InnerProductSpace

variable {I J : Type*} [Fintype J] [DecidableEq J]

private theorem fold_reflect_for_spin (β t w : ℝ) :
    SKJointKMS.fold β (β-t) w = SKJointKMS.fold β t w := by
  unfold SKJointKMS.fold
  rw [show β-(β-t)=t by ring,add_comm]

/-- The actual original positive-time root correlation at any interior
cut. Crucially, this extends the checked left-read ratio to the far side
of the same ring via the original cyclic two-spin Gibbs spectrum. -/
theorem original_rooted_clock_ratio_eq_folded_spectral
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ β t : ℝ}
    (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β) (ht : 0<t) (hbt : t<β)
    {Ω : J→ℝ} (hΩ : ∀j,0<Ω j) (g : J→ℝ)
    (b : HilbertBasis I ℝ (Fock J)) (E : I→ℝ)
    (u : I→bathDomain Ω) (hu : ∀i,(u i:Fock J)=b i)
    (he : ∀i,coupled Ω hΩ Γ g (u i)=E i • b i) :
    ratioP (originalUncenteredLoopPrior Γ β)
      (fun y=>Real.exp (originalUncenteredSpinAction β (originalFoldedBath Ω g β) y))
      (fun y=>signP y 0*signP y t)=
        ∫ w,SKJointKMS.fold β t w ∂actualThermalSpinMeasure β E (fockEntry Ω hΩ b u none) := by
  classical
  have hb : ∀ i,∃ a : bathDomain Ω,(a:Fock J)=b i ∧ coupled Ω hΩ Γ g a=E i • b i :=
    fun i=>⟨u i,hu i,he i⟩
  have hs : 0<β-t := sub_pos.mpr hbt
  have hclock : t+(β-t)=β := by ring
  let K := originalFoldedBath Ω g β
  have hc : 0<2*Real.exp (Γ*β)*originalCommonRingNormalizer Ω β :=
    mul_pos (mul_pos (by norm_num) (Real.exp_pos _)) (originalCommonRingNormalizer_pos hΩ hβ)
  have hraw := original_two_spin_raw_eq_continuous_loop hΩ Γ hΓ.le g ht hs
  have hpart := original_unmarked_partition_eq_continuous_loop_weight hΩ Γ hΓ.le g hβ
  have hnorm := original_actual_normalized_physical_spin_lag hΩ Γ g b E hb ht hs
  dsimp only at hraw hpart hnorm
  rw [hclock] at hraw hnorm
  rw [periodized_original_bare_time hΩ g hβ] at hraw hpart
  have hratio := original_closed_weight_ratio_eq_prior prior hΓ hβ (K:=K) t
  let floor := originalEigenvalue_floor hΩ Γ g b E hb
  have hspec := original_fock_spin_insertions_fold Ω hΩ Γ g b E u hu he floor hβ ht.le hbt.le
  dsimp only at hspec
  rw [←hratio,←mul_div_mul_left _ _ hc.ne',←hraw,←hpart,←hnorm]
  exact hspec

/-- Finite-temperature ordinary signed lag on the same clock, including
the opposite uncentered half by exact Boltzmann reflection. A strict
nonzero lag suffices for later Lebesgue contractions. -/
theorem original_rooted_clock_wrapped_ratio_eq_source
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ β t : ℝ}
    (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β)
    (ht : |t|<β/2) (hn : t≠0) {Ω : J→ℝ} (hΩ : ∀j,0<Ω j) (g : J→ℝ)
    (b : HilbertBasis I ℝ (Fock J)) (E : I→ℝ)
    (u : I→bathDomain Ω) (hu : ∀i,(u i:Fock J)=b i)
    (he : ∀i,coupled Ω hΩ Γ g (u i)=E i • b i) :
    ratioP (originalUncenteredLoopPrior Γ β)
      (fun y=>Real.exp (originalUncenteredSpinAction β (originalFoldedBath Ω g β) y))
      (fun y=>signP y 0*signP y (if t<0 then t+β else t))=
        SKCold.physicalCyclicResponse μ β (originalBareTime Ω g) t := by
  have hp : 0 < |t| := abs_pos.mpr hn
  have hb : |t|<β := by linarith
  have htClock : 0<(if t<0 then t+β else t) ∧ (if t<0 then t+β else t)<β := by
    by_cases h : t<0
    · rw [if_pos h]
      exact ⟨by linarith [(abs_lt.mp ht).1],by linarith⟩
    · rw [if_neg h]
      exact ⟨lt_of_le_of_ne (le_of_not_gt h) hn.symm,by linarith [(abs_lt.mp ht).2]⟩
  have hfold (w : ℝ) : SKJointKMS.fold β (if t<0 then t+β else t) w =
       SKJointKMS.fold β |t| w := by
    by_cases h : t<0
    · rw [if_pos h,abs_of_neg h,show t+β=β-(-t) by ring,fold_reflect_for_spin]
    · rw [if_neg h,abs_of_nonneg (le_of_not_gt h)]
  rw [original_rooted_clock_ratio_eq_folded_spectral prior hΓ hβ htClock.1 htClock.2
    hΩ g b E u hu he]
  simp_rw [hfold]
  rw [←original_rooted_clock_ratio_eq_folded_spectral prior hΓ hβ hp hb hΩ g b E u hu he]
  have hK : Measurable (originalFoldedBath Ω g β) := (original_foldedBath_continuous hΩ g hβ).measurable
  have heK : Function.Even (originalFoldedBath Ω g β) := by
    intro x
    unfold originalFoldedBath
    apply Finset.sum_congr rfl
    intro j _
    rw [periodicOsc_even (Ω j) β hβ]
  rw [original_loop_response_exact_centering Γ β hK heK,←periodized_original_bare_time hΩ g hβ]
  have hC := original_centered_loop_left_continuum_eq_source prior hΓ hβ
    (original_bare_time_continuous Ω g) (original_bare_time_integrable hΩ g)
    (original_bare_time_even Ω g) (original_bare_time_nonneg Ω g)
    (original_bare_time_antitone hΩ g) (show |t|∈Ioo 0 (β/2) from ⟨hp,ht⟩)
  rw [hC]
  rcases lt_or_ge t 0 with h|h
  · rw [abs_of_neg h]
    exact SKCold.physicalCyclicResponse_interior_even prior hΓ hβ
      (original_bare_time_continuous Ω g) (original_bare_time_integrable hΩ g)
      (original_bare_time_even Ω g) (original_bare_time_nonneg Ω g)
      (original_bare_time_antitone hΩ g) ht |>.symm
  · rw [abs_of_nonneg h]

end SK.PhysicalRenewal.Mehl

#print axioms SK.PhysicalRenewal.Mehl.original_rooted_clock_wrapped_ratio_eq_source
