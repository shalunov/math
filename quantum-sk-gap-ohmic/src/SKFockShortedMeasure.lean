module

public import SKFockCompactSpectral
public import SKFockRelative
public import SKJointKMSMeasure

@[expose] public section

namespace SKFock

open MeasureTheory
open scoped BigOperators ENNReal

universe u

theorem weights_to_stieltjes {J : Type*} [Countable J] (kappa p : J → ℝ) (d : ℝ) (hd : 0 < d)
    (hkappa : ∀ i, d ≤ kappa i) (hpn : ∀ i, 0 ≤ p i) (hp : Summable p) :
    ∃ σ : Measure ℝ, IsFiniteMeasure σ ∧ (∀ᵐ w ∂σ, 0 < w) ∧
      ∀ (x : ℝ), 0 ≤ x → (∫ w, w^2/(w^2+x) ∂σ) = ∑' i, p i / (kappa i+x) := by
  classical
  have hkp (i : J) := hd.trans_le (hkappa i)
  let mass (i : J) : ℝ := p i / kappa i
  let freq (i : J) : ℝ := Real.sqrt (kappa i)
  have hmn (i : J) : 0 ≤ mass i := div_nonneg (hpn i) (hkp i).le
  have hm : Summable mass :=
    (hp.div_const d).of_nonneg_of_le hmn
      (fun i => div_le_div_of_nonneg_left (hpn i) hd (hkappa i))
  let σ := SKJointKMS.atoms mass freq
  have hfreq (i : J) : 0 < freq i := Real.sqrt_pos.2 (hkp i)
  have hσpos : ∀ᵐ w ∂σ, 0 < w := by
    apply Measure.ae_sum_iff.mpr
    intro i
    exact Measure.ae_smul_measure ((ae_dirac_iff measurableSet_Ioi).mpr (hfreq i)) _
  refine ⟨σ, SKJointKMS.atoms_isFinite _ _ hmn hm, hσpos, ?_⟩
  intro x hx
  have htest (i : J) : ‖(freq i)^2/((freq i)^2+x)‖ ≤ 1 := by
    have hp' := hkp i
    rw [Real.norm_eq_abs]
    change |(Real.sqrt (kappa i))^2/((Real.sqrt (kappa i))^2+x)| ≤ 1
    rw [Real.sq_sqrt hp'.le, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    linarith
  have hi : Summable (fun i : J => mass i * ‖(freq i)^2/((freq i)^2+x)‖) :=
    hm.of_nonneg_of_le (fun i => mul_nonneg (hmn i) (norm_nonneg _))
      (fun i => mul_le_of_le_one_right (hmn i) (htest i))
  have hterm (i : J) : mass i * ((freq i)^2/((freq i)^2+x)) = p i / (kappa i+x) := by
    change p i / kappa i * ((Real.sqrt (kappa i))^2/((Real.sqrt (kappa i))^2+x)) = _
    rw [Real.sq_sqrt (hkp i).le]
    field_simp [(hkp i).ne']
  calc
    _ = ∑' i : J, mass i * ((freq i)^2/((freq i)^2+x)) :=
      SKJointKMS.atoms_integral mass freq (f := fun w : ℝ => w^2/(w^2+x)) hmn hi
    _ = _ := tsum_congr hterm

theorem mass_term_eq_resolvent (μ s y x : ℝ) (hμ : 0 ≤ μ) (hr : μ < 1) (hx : 0 ≤ x)
    (h : y + (x-1)*(μ*y) = μ*s) :
    s*y = (if μ = 0 then 0 else s^2) / ((if μ = 0 then 1 else μ⁻¹-1)+x) := by
  by_cases h0 : μ = 0
  · subst μ
    simp at h
    simp [h]
  · have hμp : 0 < μ := lt_of_le_of_ne hμ (Ne.symm h0)
    have hd : 0 < μ⁻¹-1+x := by
      have h1 := (lt_div_iff₀ hμp).2 (show 1 * μ < 1 by simpa using hr)
      rw [one_div] at h1
      linarith
    have h' : (μ⁻¹-1+x)*y = s := by
      apply (mul_left_cancel₀ h0 : μ*_ = μ*_ → _)
      rw [show μ * ((μ⁻¹-1+x)*y) = y + (x-1)*(μ*y) by field_simp; ring]
      exact h
    have hY : y = s / (μ⁻¹-1+x) := (eq_div_iff hd.ne').2 (by simpa only [mul_comm] using h')
    rw [if_neg h0, if_neg h0, hY]
    ring

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Positive compact contraction yields a finite positive Stieltjes measure of
its transformed resolvent. x=0 is allowed on this spectral conclusion. -/
theorem compact_short_stieltjes (K : E →L[ℝ] E) (hK : IsCompactOperator K)
    (hs : K.toLinearMap.IsSymmetric) (hpos : ∀ y, 0 ≤ inner ℝ (K y) y)
    (hr : ‖K‖ < 1) (hCount : ∀ {J : Type u}, HilbertBasis J ℝ E → Countable J) (s : E) :
    ∃ σ : Measure ℝ, IsFiniteMeasure σ ∧ (∀ᵐ w ∂σ, 0 < w) ∧
      ∀ (x : ℝ), 0 ≤ x → ∀ y : E, y + (x-1) • K y = K s →
        inner ℝ s y = ∫ w, w^2/(w^2+x) ∂σ := by
  classical
  obtain ⟨J, b, μ, hμ⟩ := exists_real_compact_hilbert_basis K hK hs
  have : Countable J := hCount b
  let r := ‖K‖
  have hμ0 (i : J) : 0 ≤ μ i := by
    have h := hpos (b i)
    rwa [hμ, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
      b.orthonormal.1 i, one_pow, mul_one] at h
  have hμr (i : J) : μ i ≤ r := by
    have h := K.le_opNorm (b i)
    rwa [hμ, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hμ0 i), b.orthonormal.1 i, mul_one,
      mul_one] at h
  let kappa (i : J) : ℝ := if μ i = 0 then 1 else (μ i)⁻¹ - 1
  let a (i : J) : ℝ := inner ℝ (b i) s
  let p (i : J) : ℝ := if μ i = 0 then 0 else (a i)^2
  have hκ (i : J) : 1-r ≤ kappa i := by
    by_cases hm : μ i = 0
    · have hh : 0 ≤ r := norm_nonneg _
      simp [kappa, hm, hh]
    · have hu : 0 < μ i := lt_of_le_of_ne (hμ0 i) (Ne.symm hm)
      have hle : 1 - μ i ≤ (μ i)⁻¹ - 1 := by
        rw [← one_div]
        have ht : 2 - μ i ≤ 1 / (μ i) := by
          apply (le_div_iff₀ hu).2
          nlinarith [sq_nonneg (1-μ i)]
        linarith
      exact (sub_le_sub_left (hμr i) 1).trans (by simpa only [kappa, if_neg hm] using hle)
  have hpn (i : J) : 0 ≤ p i := by by_cases hm : μ i = 0 <;> simp [p, hm, sq_nonneg]
  have hp : Summable p := by
    have ha : Summable (fun i => (a i)^2) := by
      simpa only [a, ← b.repr_apply_apply] using
        (square_summable_iff (b.repr s)).2 (lp.memℓp (b.repr s))
    exact ha.of_nonneg_of_le hpn (fun i => by by_cases hm : μ i = 0 <;> simp [p, hm, sq_nonneg])
  obtain ⟨σ, hσ, hσpos, hσeq⟩ := weights_to_stieltjes kappa p (1-r) (sub_pos.mpr hr) hκ hpn hp
  refine ⟨σ, hσ, hσpos, ?_⟩
  intro x hx y hy
  have hentry (i : J) : inner ℝ s (b i) * inner ℝ (b i) y = p i / (kappa i+x) := by
    have h := congrArg (fun z : E => inner ℝ (b i) z) hy
    simp only [inner_add_right, inner_smul_right] at h
    have key (z : E) : inner ℝ (b i) (K z) = μ i * inner ℝ (b i) z := by
      have hh := hs (b i) z
      change inner ℝ (K (b i)) z = inner ℝ (b i) (K z) at hh
      rw [hμ, inner_smul_left, RCLike.conj_to_real] at hh
      exact hh.symm
    rw [key, key] at h
    rw [real_inner_comm]
    exact mass_term_eq_resolvent (μ i) (a i) (inner ℝ (b i) y) x
      (hμ0 i) ((hμr i).trans_lt hr) hx h
  calc
    _ = ∑' i, inner ℝ s (b i) * inner ℝ (b i) y := (b.tsum_inner_mul_inner s y).symm
    _ = ∑' i, p i / (kappa i+x) := tsum_congr hentry
    _ = _ := (hσeq x hx).symm

end SKFock

#print axioms SKFock.weights_to_stieltjes
#print axioms SKFock.compact_short_stieltjes
