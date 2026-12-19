module

public import FrozenShortFractional
public import FrozenAsymMoment
public import FreePhysicalCircle
public import Mathlib.Probability.Moments.Variance

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped Classical ENNReal ProbabilityTheory

namespace Paper3.FrozenShort
open Paper3.UnfrozenUpper

def alignedSign (L : ℝ) (w : Paper3.Loop) (t : ℝ) : ℝ := 1-2*mbit L w t
theorem aligned_meas (L : ℝ) : Measurable (fun z : Paper3.Loop × ℝ => alignedSign L z.1 z.2) :=
  measurable_const.sub (measurable_const.mul (mbit_meas L))
theorem aligned_abs (L : ℝ) (w : Paper3.Loop) (t : ℝ) : |alignedSign L w t| ≤ 1 := by
  unfold alignedSign mbit
  split <;> norm_num

theorem aligned_pair (L : ℝ) (w : Paper3.Loop) (s t : ℝ) :
    alignedSign L w s * alignedSign L w t = 1-2*disbit w s t := by
  unfold alignedSign mbit disbit
  cases Paper3.value w s <;> cases Paper3.value w t <;> cases minoritySign L w <;> norm_num

theorem product_minus_pointwise (L : ℝ) (p : ℕ) (ws : Fin p → Paper3.Loop) (t : ℝ) :
    (1-productSign (alignedSign L) p ws t)/2 ≤ ∑ i, mbit L (ws i) t :=
  Paper3.FreePair.Circle.pair_cost_le_sum (fun i => Paper3.value (ws i) t = minoritySign L (ws i))

theorem product_minus_length {L : ℝ} {C : Set ℝ} (hCL : C⊆Icc 0 L)
    (p : ℕ) (ws : Fin p → Paper3.Loop) :
    totalMinus (volume.restrict C) (alignedSign L) p ws ≤ ∑ i, minorOcc L C (ws i) := by
  have hi : IsFiniteMeasure (volume.restrict C) :=
    isFiniteMeasure_restrict.mpr (ne_of_lt ((measure_mono hCL).trans_lt measure_Icc_lt_top))
  have h1 (i : Fin p) : Integrable (mbit L (ws i)) (volume.restrict C) :=
    integrable_bit_general ((mbit_meas L).comp (f := fun t : ℝ => (ws i, t)) (measurable_const.prodMk measurable_id)) (mbit_bounds L (ws i))
  simp only [totalMinus,minorOcc]
  rw [← integral_finsetSum _ (fun i _ => h1 i)]
  exact integral_mono (minus_weight_integrable _ _ p (aligned_meas L) (aligned_abs L) ws)
    (integrable_finsetSum _ (fun i _ => h1 i)) (product_minus_pointwise L p ws)

theorem iid_second_upper {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (h : Ω → ℝ) (hh : Measurable h) (H : ℝ) (hb : ∀ x, 0≤h x ∧ h x≤H) (p : ℕ) :
    (∫ r : Fin p → Ω, (∑ i, h (r i))^2 ∂iid μ p) ≤
      p*(∫ x, h x^2 ∂μ) + (p*(∫ x,h x ∂μ))^2 := by
  let S (r : Fin p → Ω) := ∑ i, h (r i)
  let I := iid μ p
  have hlp : MemLp h 2 μ :=
    memLp_of_bounded (ae_of_all _ hb) hh.aestronglyMeasurable 2
  have hSc : Measurable S := Finset.measurable_sum univ (fun i _ => hh.comp (measurable_pi_apply i))
  have hS : MemLp S 2 I := memLp_of_bounded (ae_of_all _
    (fun r => ⟨sum_nonneg (fun i _ => (hb (r i)).1),
      by simpa using sum_le_sum (s:=univ) (fun i _ => (hb (r i)).2)⟩)) hSc.aestronglyMeasurable 2
  have hv := variance_sum_pi (Ω:=fun _ : Fin p => Ω) (μ:=fun _ => μ) (X:=fun _ => h) (fun _ => hlp)
  have hhS : (∑ i : Fin p, fun ω : Fin p → Ω => h (ω i)) = S := by
    funext r
    simp [Finset.sum_apply,S]
  rw [hhS] at hv
  change variance S I = (∑ _ : Fin p, variance h μ) at hv
  rw [variance_eq_sub hS,variance_eq_sub hlp] at hv
  have hi (j : Fin p) : Integrable (fun r : Fin p → Ω => h (r j)) I :=
    integrable_comp_eval (hlp.integrable (by norm_num))
  have he (j : Fin p) : (∫ r : Fin p → Ω, h (r j) ∂I) = ∫ w, h w ∂μ :=
    by
      have he := (measurePreserving_eval (fun _ : Fin p => μ) j).map_eq
      have hh' : AEStronglyMeasurable h (I.map (Function.eval j)) := hh.aestronglyMeasurable
      rw [← he]
      exact (integral_map (measurable_pi_apply j).aemeasurable hh').symm
  have hmean : (∫ r, S r ∂I) = p * ∫ x,h x ∂μ := by
    unfold S
    rw [integral_finsetSum _ (fun j _ => hi j)]
    simp [he]
  simp only [Pi.pow_apply,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hv
  rw [hmean] at hv
  change (∫ r, S r^2 ∂I) ≤ _
  nlinarith [mul_nonneg (Nat.cast_nonneg p : (0:ℝ)≤p) (sq_nonneg (∫ x,h x ∂μ))]

theorem product_occupation_second {L : ℝ} {C : Set ℝ} (hL : 0≤L) (hCL : C⊆Icc 0 L)
    (ν : Measure Paper3.Loop) [IsProbabilityMeasure ν] (p : ℕ) :
    (∫ r, (totalMinus (volume.restrict C) (alignedSign L) p r)^2 ∂iid ν p) ≤
      p*(∫ ω, (minorOcc L C ω)^2 ∂ν) + (p*(∫ ω,minorOcc L C ω ∂ν))^2 := by
  let V := volume.restrict C
  have hi : IsFiniteMeasure V := isFiniteMeasure_restrict.mpr
     (ne_of_lt ((measure_mono hCL).trans_lt measure_Icc_lt_top))
  refine le_trans ?_ (iid_second_upper ν _ (minorOcc_meas L C) _ (minorOcc_half hL hCL) p)
  apply integral_mono_of_nonneg
  · exact ae_of_all _ (fun _ => sq_nonneg _)
  · have hsum : Measurable (fun r : Fin p → Paper3.Loop => ∑ i, minorOcc L C (r i)) :=
      Finset.measurable_sum univ (fun i _ => (minorOcc_meas L C).comp (measurable_pi_apply i))
    refine Integrable.of_bound (hsum.pow_const 2).aestronglyMeasurable ((p*(L/2))^2) ?_
    apply ae_of_all
    intro r
    have h₀ : 0≤∑ i,minorOcc L C (r i) := sum_nonneg fun i _ => (minorOcc_half hL hCL (r i)).1
    have h₁ : (∑ i,minorOcc L C (r i))≤p*(L/2) := by
      simpa using sum_le_sum (s:=univ) (fun i _ => (minorOcc_half hL hCL (r i)).2)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ h₀ h₁ _
  · apply ae_of_all
    intro r
    exact pow_le_pow_left₀ (totalMinus_range V _ p (aligned_meas L) (aligned_abs L) r).1
      (product_minus_length hCL p r) _

theorem aligned_mean (L : ℝ) (ν : Measure Paper3.Loop) [IsProbabilityMeasure ν] (t : ℝ) :
    (∫ w, alignedSign L w t ∂ν) = 1-2*mprob L ν t := by
  have hm : Integrable (fun w => mbit L w t) ν := integrable_bit_general (μ:=ν)
    ((mbit_meas L).comp (f := fun w : Paper3.Loop => (w, t)) (measurable_id.prodMk measurable_const)) (fun w => mbit_bounds L w t)
  unfold alignedSign mprob
  rw [integral_sub (integrable_const _) (hm.const_mul _),integral_const_mul]
  simp

theorem minorOcc_expectation {L : ℝ} {C : Set ℝ} (hCL : C⊆Icc 0 L)
    (ν : Measure Paper3.Loop) [IsProbabilityMeasure ν] :
    (∫ w, minorOcc L C w ∂ν) = ∫ t in C, mprob L ν t := by
  let V := volume.restrict C
  have hi : IsFiniteMeasure V :=
    isFiniteMeasure_restrict.mpr (ne_of_lt ((measure_mono hCL).trans_lt measure_Icc_lt_top))
  change (∫ w, ∫ t, mbit L w t ∂V ∂ν) = _
  exact integral_integral_swap (integrable_bit_general (μ:=ν.prod V)
    (mbit_meas L) (fun z => mbit_bounds L z.1 z.2))

theorem first_loss_product {L : ℝ} {C : Set ℝ} (hCL : C⊆Icc 0 L)
    (ν : Measure Paper3.Loop) [IsProbabilityMeasure ν] (p : ℕ) :
    (∫ t in C, (1-(1-2*mprob L ν t)^p)) =
      2*(∫ r, totalMinus (volume.restrict C) (alignedSign L) p r ∂iid ν p) := by
  let V := volume.restrict C
  have hi : IsFiniteMeasure V :=
    isFiniteMeasure_restrict.mpr (ne_of_lt ((measure_mono hCL).trans_lt measure_Icc_lt_top))
  let I := iid ν p
  have hpow (t : ℝ) : (1-2*mprob L ν t)^p = singlePower ν (alignedSign L) p t := by simp [singlePower,aligned_mean]
  have hpInt : Integrable (singlePower ν (alignedSign L) p) V := by
    have hm : Measurable (fun t => ∫ w, alignedSign L w t ∂ν) :=
      (aligned_meas L).stronglyMeasurable.integral_prod_left'.measurable
    have h (t : ℝ) : |∫ w, alignedSign L w t ∂ν| ≤ 1 := by
      simpa [Real.norm_eq_abs] using
        (norm_integral_le_of_norm_le_const (μ:=ν) (f:=fun w => alignedSign L w t)
          (ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact aligned_abs L w t))
    apply Integrable.of_bound (hm.pow_const p).aestronglyMeasurable 1
    apply ae_of_all
    intro t
    change ‖(∫ w, alignedSign L w t ∂ν)^p‖ ≤ 1
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (h t)
  simp_rw [hpow]
  change (∫ t, (1-singlePower ν (alignedSign L) p t) ∂V) = _
  rw [integral_sub (integrable_const _) hpInt,integral_const,smul_eq_mul,mul_one,
    first_moment ν V (alignedSign L) p (aligned_meas L) (aligned_abs L)]
  have hf := totalMinus_int ν V (alignedSign L) p (aligned_meas L) (aligned_abs L)
  have hh : Integrable (fun r => (2:ℝ)*totalMinus V (alignedSign L) p r) I := hf.const_mul _
  rw [integral_sub (integrable_const _) hh,integral_const_mul]
  simp [integral_const,I,V]

end Paper3.FrozenShort
#print axioms Paper3.FrozenShort.product_occupation_second
#print axioms Paper3.FrozenShort.first_loss_product
