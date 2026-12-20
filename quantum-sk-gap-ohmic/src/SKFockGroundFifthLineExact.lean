module

public import SKFockExactFifthRow
public import SKFockGroundThirdLineExact

@[expose] public section

namespace SKFock

open MeasureTheory Filter Set
open scoped InnerProductSpace BigOperators ENNReal

variable {I L : Type*} [Fintype L] [DecidableEq L]

theorem actualGroundSpinMeasure_absMoment_integrable {I : Type*} {E : I → ℝ} {i₀ : I}
    [Finite (GroundLabels E i₀)] (a : I → I → ℝ) (hm : ∀ j, E i₀≤E j) (p : ℕ)
    (hRows : ∀ i : GroundLabels E i₀, Summable (fun j => (E j-E i₀)^p*(a i.1 j)^2)) :
    Integrable (fun w : ℝ=>|w|^p) (actualGroundSpinMeasure E i₀ a) := by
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
  exact hI

/-- Canonical iterated operator on a genuine original eigenvector. Its
number-domain membership follows from the verified all-power eigenvector
domain, not from any identification with pointwise spatial multiplication. -/
noncomputable def originalEigenBathCube (Ω : L→ℝ) (hΩ : ∀ j,0<Ω j)
    (Γ : ℝ) (g : L→ℝ) (ell : ℝ) (u : bathDomain Ω)
    (he : coupled Ω hΩ Γ g u=ell • u.1) : bathDomain Ω :=
  let ho := original_eigenvector_all_half_powers Ω hΩ Γ g ell u he 5
  powerTwoInDomain Ω hΩ
    (rawWardB g (rawWardB g (rawWardB g u.1)))
    (rawWardB_power g (rawWardB_power g (rawWardB_power g ho)))

noncomputable def originalGroundCubicMean (Ω : L→ℝ) (hΩ : ∀ j,0<Ω j)
    (Γ : ℝ) (g : L→ℝ) (E : I→ℝ)
    (u : I→bathDomain Ω) (he : ∀ i,coupled Ω hΩ Γ g (u i)=E i • (u i).1)
    (i₀ : I) : ℝ :=
  (∑' i : GroundLabels E i₀,
    ⟪spinZ (u i.1).1,(originalEigenBathCube Ω hΩ Γ g (E i.1) (u i.1) (he i.1) : Fock L)⟫_ℝ)/
    groundMultiplicity E i₀

/-- Export the already exact original pull-through contraction in the
same ground mixture used by both the third and the fifth moment. -/
theorem original_groundMixture_force_line_exact (Ω : L → ℝ) (hΩ : ∀ j,0<Ω j)
    (Γ : ℝ) (g : L → ℝ) (b : HilbertBasis I ℝ (Fock L)) (E : I → ℝ)
    (u : I → bathDomain Ω) (hu : ∀ i,(u i : Fock L)=b i)
    (he : ∀ i,coupled Ω hΩ Γ g (u i)=E i • b i) (i₀ : I) (hm : ∀ j,E i₀≤E j)
    [Finite (GroundLabels E i₀)] :
    let a := fockEntry Ω hΩ b u none
    let ν := actualGroundSpinMeasure E i₀ a
    let K (t : ℝ) := ∑ l,(g l)^2*Transfer.free (Ω l) t
    (∫ t,K t*Passive.line ν t)=(mixtureScale E i₀)^2 *
      (∑' i : GroundLabels E i₀,-⟪spinZ (u i.1).1,wardBathField Ω hΩ g (u i.1)⟫_ℝ) := by
  classical
  intro a ν K
  let S := (mixtureScale E i₀)^2
  let q (i : GroundLabels E i₀) := -⟪spinZ (u i.1).1,wardBathField Ω hΩ g (u i.1)⟫_ℝ
  let := Fintype.ofFinite (GroundLabels E i₀)
  have : Countable I := occupation_hilbert_basis_countable b
  have : IsFiniteMeasure ν := actualGroundSpinMeasure_finite E i₀ a
    (fun i => (fockEntry_l2 Ω hΩ b u none i).1)
  have hn : ∀ᵐ w ∂ν,0≤w := actualGroundSpinMeasure_support E i₀ a hm
  have hMode (l : L) := ward_free_mul_line_integral ν hn (hΩ l)
  have hForce (i : GroundLabels E i₀) :
      q i=∑ l,2*(g l)^2*(∑' j,(a i.1 j)^2/(Ω l+(E j-E i₀))) := by
    have hmin (j : I) : E i.1≤E j := i.property.le.trans (hm j)
    change -⟪spinZ (u i.1).1,wardBathField Ω hΩ g (u i.1)⟫_ℝ=_
    rw [original_ground_ZB_resolvent Ω hΩ Γ g b E u hu he i.1 hmin]
    apply Finset.sum_congr rfl
    intro l _
    congr 1
    apply tsum_congr
    intro j
    have hZ : ⟪spinZ (u i.1).1,b j⟫_ℝ=a i.1 j := real_inner_comm _ _
    rw [hZ,i.property]
  have hRes (l : L) : (∫ w,(Ω l+max w 0)⁻¹ ∂ν) =
      S*∑ i : GroundLabels E i₀,∑' j,(a i.1 j)^2/(Ω l+(E j-E i₀)) := by
    have h := actual_groundMixture_positive_resolvent Ω hΩ Γ g b E u hu he i₀ hm (hΩ l)
    dsimp only at h
    rw [tsum_fintype,div_eq_inv_mul] at h
    rw [show S=(groundMultiplicity E i₀)⁻¹ from mixtureScale_sq E i₀]
    exact h
  change (∫ t,K t*Passive.line ν t)=S*(∑' i : GroundLabels E i₀,q i)
  rw [tsum_fintype]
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

/-- Exact fifth f-sum of the literal full minimizing Gibbs eigenspace.
Only the final normalized operator cubic is still to be evaluated via
the separately checked physical endpoint. -/
theorem original_groundMixture_fifth_line_exact (Ω : L→ℝ) (hΩ : ∀ j,0<Ω j)
    (Γ : ℝ) (g : L→ℝ) (b : HilbertBasis I ℝ (Fock L)) (E : I→ℝ)
    (u : I→bathDomain Ω) (hu : ∀ i,(u i : Fock L)=b i)
    (he : ∀ i,coupled Ω hΩ Γ g (u i)=E i • b i) (i₀ : I) (hm : ∀ j,E i₀≤E j) :
    let hEu (i : I) : coupled Ω hΩ Γ g (u i)=E i • (u i).1 := (hu i).symm ▸ he i
    let ν := actualGroundSpinMeasure E i₀ (fockEntry Ω hΩ b u none)
    let K (t : ℝ) := ∑ j,(g j)^2*Transfer.free (Ω j) t
    (∫ w,|w|^5 ∂ν)=16*Γ^4*(∫ w,|w| ∂ν)+64*Γ^4*(∫ t,K t*Passive.line ν t)
      +16*Γ^2*(∑ j,Ω j*(g j)^2)-32*Γ^2*originalGroundCubicMean Ω hΩ Γ g E u hEu i₀ := by
  classical
  intro hEu ν K
  let a := fockEntry Ω hΩ b u none
  let q (i : GroundLabels E i₀) := -⟪spinZ (u i.1).1,wardBathField Ω hΩ g (u i.1)⟫_ℝ
  let c (i : GroundLabels E i₀) :=
    ⟪spinZ (u i.1).1,(originalEigenBathCube Ω hΩ Γ g (E i.1) (u i.1) (hEu i.1) : Fock L)⟫_ℝ
  let m (i : GroundLabels E i₀) := ∑' j,(E j-E i₀)*(a i.1 j)^2
  let D := ∑ j,Ω j*(g j)^2
  let S := (mixtureScale E i₀)^2
  have hG := original_gibbs_summable Ω hΩ Γ g b E (fun i=>⟨u i,hu i,he i⟩) 1 zero_lt_one
  have hG' : Summable (fun i=>Real.exp (-E i)) := by simpa only [neg_one_mul] using hG
  have := groundLabels_finite E i₀ hG'
  let := Fintype.ofFinite (GroundLabels E i₀)
  have h₁ (i : GroundLabels E i₀) :
      Summable (fun j=>(E j-E i₀)^1*(a i.1 j)^2) := by
    simpa only [pow_one,←i.property] using (original_spin_first_moment Ω hΩ Γ g b E u hu he i.1).1
  have h₅ (i : GroundLabels E i₀) :
      Summable (fun j=>(E j-E i₀)^5*(a i.1 j)^2) ∧
      (∑' j,(E j-E i₀)^5*(a i.1 j)^2)=16*Γ^4*m i+64*Γ^4*q i+16*Γ^2*D-32*Γ^2*c i := by
    obtain ⟨A,hA,hs,hf⟩ := original_spin_fifth_exact_row Ω hΩ Γ g b E u hu he i.1
    have hEq : A=originalEigenBathCube Ω hΩ Γ g (E i.1) (u i.1) (hEu i.1) :=
      Subtype.ext (lp.ext hA)
    rw [hEq] at hf
    refine ⟨by simpa only [←i.property] using hs,?_⟩
    simpa only [i.property,m,q,D,c,mul_neg,sub_eq_add_neg] using hf
  have hQ : (∫ t,K t*Passive.line ν t)=S*(∑' i : GroundLabels E i₀,q i) :=
    original_groundMixture_force_line_exact Ω hΩ Γ g b E u hu he i₀ hm
  have h1 := actualGroundSpinMeasure_absMoment_avg a hm 1 h₁
  have h5 := actualGroundSpinMeasure_absMoment_avg a hm 5 (fun i=>(h₅ i).1)
  simp only [pow_one] at h1
  have hC : originalGroundCubicMean Ω hΩ Γ g E u hEu i₀ = S*(∑' i : GroundLabels E i₀,c i) := by
    rw [show S=(groundMultiplicity E i₀)⁻¹ from mixtureScale_sq E i₀]
    exact div_eq_inv_mul _ _
  rw [h1,h5,hQ,hC]
  simp_rw [fun i => (h₅ i).2,tsum_fintype]
  change S*(∑ i : GroundLabels E i₀,
    (16*Γ^4*m i+64*Γ^4*q i+16*Γ^2*D-32*Γ^2*c i)) =
      16*Γ^4*(S*∑ i : GroundLabels E i₀,m i)+64*Γ^4*(S*∑ i : GroundLabels E i₀,q i)
        +16*Γ^2*D-32*Γ^2*(S*∑ i : GroundLabels E i₀,c i)
  have hLen : (Fintype.card (GroundLabels E i₀) : ℝ)=groundMultiplicity E i₀ := by
    rw [groundMultiplicity,Nat.card_eq_fintype_card]
  have hNorm : S*groundMultiplicity E i₀=1 := by
    change (mixtureScale E i₀)^2*groundMultiplicity E i₀=1
    rw [mixtureScale_sq,inv_mul_cancel₀ (groundMultiplicity_pos E i₀).ne']
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,hLen]
  linear_combination (16*Γ^2*D) * hNorm

end SKFock

#print axioms SKFock.original_groundMixture_force_line_exact
#print axioms SKFock.original_groundMixture_fifth_line_exact
