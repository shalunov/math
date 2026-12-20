module

public import SKFockThirdWardMoment
public import SKFockFixedBathGroundSpin

@[expose] public section

namespace SKFock

open MeasureTheory
open scoped BigOperators ENNReal

variable {I L : Type*} [Fintype L] [DecidableEq L]

/-- Uniform positive third selected moment of the true finite Hamiltonian.
The bound sees the Gibbs ground projection, not a substituted pure state. -/
theorem original_groundMixture_spin_third_cap (Ω : L → ℝ) (hΩ : ∀ j,0<Ω j)
    (Γ : ℝ) (g : L → ℝ) (b : HilbertBasis I ℝ (Fock L)) (E : I → ℝ)
    (u : I → bathDomain Ω) (hu : ∀ i, (u i : Fock L)=b i)
    (he : ∀ i, coupled Ω hΩ Γ g (u i)=E i • b i) (i₀ : I) (hm : ∀ j, E i₀≤E j) :
    (∫⁻ w, ENNReal.ofReal (|w|^3) ∂actualGroundSpinMeasure E i₀ (fockEntry Ω hΩ b u none)) ≤
      ENNReal.ofReal (4*Γ^2*(2*|Γ|+4*∑ l, (g l)^2/Ω l)) := by
  classical
  let a := fockEntry Ω hΩ b u none
  let m (p : FullGroundTransitions E i₀) := (E p.2-E i₀)^3*(a p.1 p.2)^2
  let S := (mixtureScale E i₀)^2
  let Q := 4*Γ^2*(2*|Γ|+4*∑ l, (g l)^2/Ω l)
  have hG := original_gibbs_summable Ω hΩ Γ g b E (fun i => ⟨u i,hu i,he i⟩) 1 zero_lt_one
  have hG' : Summable (fun i => Real.exp (-E i)) := by simpa only [neg_one_mul] using hG
  have := groundLabels_finite E i₀ hG'
  let := Fintype.ofFinite (GroundLabels E i₀)
  have hrow (i : GroundLabels E i₀) : Summable (fun j => m (i,j)) ∧
      (∑' j, m (i,j))≤Q := by
    have hmin (j : I) : E i.1≤E j := i.property.le.trans (hm j)
    simpa only [m,Q,← i.property] using original_ground_spin_third_cap Ω hΩ Γ g b E u hu he i.1 hmin
  have hm0 (p : FullGroundTransitions E i₀) : 0≤m p :=
    mul_nonneg (pow_nonneg (sub_nonneg.mpr (hm p.2)) _) (sq_nonneg _)
  have hsum : Summable m := (summable_prod_of_nonneg hm0).mpr
    ⟨fun i => (hrow i).1,summable_of_hasFiniteSupport (Set.toFinite _)⟩
  have hMul (p : FullGroundTransitions E i₀) :
      ENNReal.ofReal (actualGroundSpinWeight E i₀ a p) * ENNReal.ofReal (|E p.2-E i₀|^3) =
      ENNReal.ofReal (S*m p) := by
    rw [← ENNReal.ofReal_mul (show 0≤actualGroundSpinWeight E i₀ a p from sq_nonneg _),
      abs_of_nonneg (sub_nonneg.mpr (hm p.2))]
    congr 1
    dsimp [actualGroundSpinWeight,S,m]
    ring
  have hIntegral : (∫⁻ w, ENNReal.ofReal (|w|^3) ∂actualGroundSpinMeasure E i₀ a) =
      ∑' p : FullGroundTransitions E i₀, ENNReal.ofReal (S*m p) := by
    unfold actualGroundSpinMeasure SKJointKMS.atoms
    rw [lintegral_sum_measure]
    apply tsum_congr
    intro p
    rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
    exact hMul p
  change (∫⁻ w, ENNReal.ofReal (|w|^3) ∂actualGroundSpinMeasure E i₀ a) ≤ ENNReal.ofReal Q
  rw [hIntegral,← ENNReal.ofReal_tsum_of_nonneg (fun p => mul_nonneg (sq_nonneg _) (hm0 p))
    (hsum.mul_left S),tsum_mul_left,hsum.tsum_prod]
  apply ENNReal.ofReal_le_ofReal
  have hlen : (∑' _ : GroundLabels E i₀, Q)=groundMultiplicity E i₀*Q := by
    rw [groundMultiplicity,tsum_fintype,Nat.card_eq_fintype_card]
    simp
  refine (mul_le_mul_of_nonneg_left
    (Summable.tsum_le_tsum (fun i => (hrow i).2) (summable_of_hasFiniteSupport ?_)
      (summable_of_hasFiniteSupport ?_)) (sq_nonneg _)).trans_eq ?_
  · exact Set.toFinite _
  · exact Set.toFinite _
  · rw [hlen,mixtureScale_sq,←mul_assoc,
      inv_mul_cancel₀ (groundMultiplicity_pos E i₀).ne',one_mul]

/-- No uniform oscillator-frequency cap, number cap, cutoff ground choice,
or true ring/path identity is needed for this physical cutoff moment bound. -/
theorem CutoffGround.gibbsMixLaw_third_cutoff_cap {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hpos : ∀ᵐ w ∂μ, 0<w) (hχ : Integrable (fun w => 2/w) μ)
    {Γ : ℝ} {n : ℕ} (b : CutoffGround μ Γ n) :
    (∫⁻ w, ENNReal.ofReal (|w|^3) ∂b.gibbsMixLaw) ≤
      ENNReal.ofReal (8*Γ^2*(|Γ|+∫ w, 2/w ∂μ)) := by
  refine (original_groundMixture_spin_third_cap (cutoffGrid n) (cutoffGrid_pos n) Γ
    (oscillatorCoupling μ n) b.basis b.energy b.vec b.vec_exact b.eigen b.i₀ b.minimizing).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hS := (original_bare_cutoff_axis μ hpos hχ 0 le_rfl).2 n
  have he : (∑ l, 2*cutoffGrid n l*(Real.sqrt (cutoffWeight μ n l))^2/((cutoffGrid n l)^2+0)) =
      2*∑ l, (oscillatorCoupling μ n l)^2/cutoffGrid n l := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    change _=2*((Real.sqrt (cutoffWeight μ n l))^2/cutoffGrid n l)
    field_simp [(cutoffGrid_pos n l).ne']; ring
  rw [he] at hS
  nlinarith [mul_le_mul_of_nonneg_left hS (show 0≤8*Γ^2 by positivity)]

end SKFock

#print axioms SKFock.original_groundMixture_spin_third_cap
#print axioms SKFock.CutoffGround.gibbsMixLaw_third_cutoff_cap
