module

public import SKFockGroundWardLineFubini

@[expose] public section

namespace SKFock

open MeasureTheory Filter Set
open scoped InnerProductSpace BigOperators ENNReal

/-- Reassemble a genuine spectral moment of the finite Gibbs ground
projection out of every normalized, true minimizing eigenvector. -/
theorem actualGroundSpinMeasure_absMoment_avg {I : Type*} {E : I → ℝ} {i₀ : I}
    [Finite (GroundLabels E i₀)] (a : I → I → ℝ) (hm : ∀ j, E i₀≤E j) (p : ℕ)
    (hRows : ∀ i : GroundLabels E i₀, Summable (fun j => (E j-E i₀)^p*(a i.1 j)^2)) :
    (∫ w, |w|^p ∂actualGroundSpinMeasure E i₀ a) =
      (mixtureScale E i₀)^2 * (∑' i : GroundLabels E i₀, ∑' j, (E j-E i₀)^p*(a i.1 j)^2) := by
  classical
  let m (z : FullGroundTransitions E i₀) := (E z.2-E i₀)^p*(a z.1 z.2)^2
  let S := (mixtureScale E i₀)^2
  have hm0 (z : FullGroundTransitions E i₀) : 0≤m z :=
    mul_nonneg (pow_nonneg (sub_nonneg.mpr (hm z.2)) _) (sq_nonneg _)
  have hsum : Summable m := (summable_prod_of_nonneg hm0).mpr
    ⟨hRows,summable_of_hasFiniteSupport (Set.toFinite _)⟩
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
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun z => mul_nonneg (sq_nonneg _) (hm0 z))
    (hsum.mul_left S),tsum_mul_left,hsum.tsum_prod] at hIntegral
  have hMeas : Measurable (fun w : ℝ => |w|^p) := by fun_prop
  have h0 : 0 ≤ᵐ[actualGroundSpinMeasure E i₀ a] (fun w : ℝ => |w|^p) :=
    Eventually.of_forall (fun w => pow_nonneg (abs_nonneg w) p)
  have hI : Integrable (fun w : ℝ => |w|^p) (actualGroundSpinMeasure E i₀ a) :=
    (lintegral_ofReal_ne_top_iff_integrable hMeas.aestronglyMeasurable h0).mp
      (by rw [hIntegral]; exact ENNReal.ofReal_ne_top)
  rw [← ofReal_integral_eq_lintegral_ofReal hI h0] at hIntegral
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae h0)
    (mul_nonneg (sq_nonneg _) (tsum_nonneg (fun i => tsum_nonneg (fun j => hm0 (i,j)))))).mp hIntegral

variable {I L : Type*} [Fintype L] [DecidableEq L]

/-- The exact R102 third moment identity at any genuine finite oscillator
cutoff. Q is the two-sided overlap of its literal bare and physical line
lags, obtained by Pull-through + Fubini, not assumed as a tilted path input. -/
theorem original_groundMixture_third_line_exact (Ω : L → ℝ) (hΩ : ∀ j,0<Ω j)
    (Γ : ℝ) (g : L → ℝ) (b : HilbertBasis I ℝ (Fock L)) (E : I → ℝ)
    (u : I → bathDomain Ω) (hu : ∀ i, (u i : Fock L)=b i)
    (he : ∀ i, coupled Ω hΩ Γ g (u i)=E i • b i) (i₀ : I) (hm : ∀ j, E i₀≤E j) :
    let ν := actualGroundSpinMeasure E i₀ (fockEntry Ω hΩ b u none)
    let K (t : ℝ) := ∑ l, (g l)^2*Transfer.free (Ω l) t
    (∫ w, |w|^3 ∂ν)=4*Γ^2*((∫ w, |w| ∂ν)+2*∫ t, K t*Passive.line ν t) := by
  classical
  intro ν K
  let a := fockEntry Ω hΩ b u none
  let S := (mixtureScale E i₀)^2
  let mb (i : GroundLabels E i₀) := 2*Γ*⟪spinXLinear (b i.1),b i.1⟫_ℝ
  let q (i : GroundLabels E i₀) :=
    -⟪spinZ (u i.1 : Fock L),wardBathField Ω hΩ g (u i.1)⟫_ℝ
  have : Countable I := occupation_hilbert_basis_countable b
  have hG := original_gibbs_summable Ω hΩ Γ g b E (fun i => ⟨u i,hu i,he i⟩) 1 zero_lt_one
  have hG' : Summable (fun i => Real.exp (-E i)) := by simpa only [neg_one_mul] using hG
  have := groundLabels_finite E i₀ hG'
  let := Fintype.ofFinite (GroundLabels E i₀)
  have : IsFiniteMeasure ν := actualGroundSpinMeasure_finite E i₀ a
    (fun i => (fockEntry_l2 Ω hΩ b u none i).1)
  have hn : ∀ᵐ w ∂ν, 0≤w := actualGroundSpinMeasure_support E i₀ a hm
  have h₁ (i : GroundLabels E i₀) :
      Summable (fun j => (E j-E i₀)^1*(a i.1 j)^2) ∧
        (∑' j, (E j-E i₀)^1*(a i.1 j)^2)=mb i := by
    have h := original_spin_first_moment Ω hΩ Γ g b E u hu he i.1
    exact ⟨by simpa only [pow_one,←i.property] using h.1,
      by simpa only [pow_one,mb,←i.property] using h.2.1⟩
  have h₃ (i : GroundLabels E i₀) :
      Summable (fun j => (E j-E i₀)^3*(a i.1 j)^2) ∧
        (∑' j, (E j-E i₀)^3*(a i.1 j)^2)=4*Γ^2*(mb i+2*q i) := by
    have h := original_spin_transition_third_moment Ω hΩ Γ g b E u hu he i.1
    exact ⟨by simpa only [←i.property] using h.1,
      by simpa only [mb,q,←i.property, mul_neg,sub_eq_add_neg] using h.2⟩
  have hQ :
      (∫ t, K t*Passive.line ν t)=S*∑ i : GroundLabels E i₀, q i := by
    have hMode (l : L) := ward_free_mul_line_integral ν hn (hΩ l)
    have hForce (i : GroundLabels E i₀) :
        q i=∑ l, 2*(g l)^2*(∑' j,(a i.1 j)^2/(Ω l+(E j-E i₀))) := by
      have hmin (j : I) : E i.1≤E j := i.property.le.trans (hm j)
      change -⟪spinZ (u i.1 : Fock L),wardBathField Ω hΩ g (u i.1)⟫_ℝ = _
      rw [original_ground_ZB_resolvent Ω hΩ Γ g b E u hu he i.1 hmin]
      apply Finset.sum_congr rfl
      intro l _
      congr 1
      apply tsum_congr
      intro j
      have hZ : ⟪spinZ (u i.1 : Fock L),b j⟫_ℝ = a i.1 j :=
        real_inner_comm (b j) (spinZ (u i.1 : Fock L))
      rw [hZ,i.property]
    have hRes (l : L) : (∫ w, (Ω l+max w 0)⁻¹ ∂ν) =
        S*∑ i : GroundLabels E i₀, ∑' j, (a i.1 j)^2/(Ω l+(E j-E i₀)) := by
      have h := actual_groundMixture_positive_resolvent Ω hΩ Γ g b E u hu he i₀ hm (hΩ l)
      dsimp only at h
      rw [tsum_fintype,div_eq_inv_mul] at h
      rw [show S=(groundMultiplicity E i₀)⁻¹ from mixtureScale_sq E i₀]
      exact h
    unfold K
    simp_rw [Finset.sum_mul,mul_assoc]
    rw [integral_finsetSum Finset.univ (fun l _ => (hMode l).1.const_mul _)]
    simp_rw [integral_const_mul,fun l => (hMode l).2,hRes,hForce]
    rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    simp_rw [Finset.mul_sum,mul_assoc]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have h₁' := actualGroundSpinMeasure_absMoment_avg a hm 1 (fun i => (h₁ i).1)
  have h₃' := actualGroundSpinMeasure_absMoment_avg a hm 3 (fun i => (h₃ i).1)
  change (∫ w, |w|^3 ∂ν)=4*Γ^2*((∫ w, |w| ∂ν)+2*∫ t, K t*Passive.line ν t)
  simp only [pow_one] at h₁'
  have hMb (i : GroundLabels E i₀) : (∑' j, (E j-E i₀)*(a i.1 j)^2)=mb i := by
    simpa only [pow_one] using (h₁ i).2
  rw [h₁',h₃',hQ,tsum_fintype,tsum_fintype]
  simp_rw [hMb,fun i => (h₃ i).2]
  change S*(∑ i : GroundLabels E i₀, 4*Γ^2*(mb i+2*q i)) =
    4*Γ^2*(S*(∑ i : GroundLabels E i₀, mb i)+2*(S*∑ i : GroundLabels E i₀, q i))
  have hSum : (∑ i : GroundLabels E i₀, 4*Γ^2*(mb i+2*q i)) =
      4*Γ^2*((∑ i : GroundLabels E i₀, mb i)+2*(∑ i : GroundLabels E i₀, q i)) := by
    simp only [Finset.mul_sum,mul_add,Finset.sum_add_distrib]
  rw [hSum]
  ring

end SKFock

#print axioms SKFock.actualGroundSpinMeasure_absMoment_avg
#print axioms SKFock.original_groundMixture_third_line_exact
