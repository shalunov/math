module

public import SKGroundGibbsWeights

@[expose] public section

namespace SKFock

open Filter
open scoped Topology InnerProductSpace

variable {I L : Type*} [Fintype L] [DecidableEq L]

noncomputable def boundedSingleGibbs (E A : I→ℝ) (β : ℝ) : ℝ :=
  ((∑' i,Real.exp (-β*E i)*A i) / fockPartition β E)

theorem bounded_single_gibbs_tendsto_ground (E A : I→ℝ) (i₀ : I)
    (hmin : ∀ j,E i₀≤E j) (hG : Summable (fun i=>Real.exp (-E i)))
    {C : ℝ} (_hC : 0≤C) (hA : ∀ i,|A i|≤C) :
    Tendsto (boundedSingleGibbs E A) atTop
      (𝓝 ((∑' i : GroundLabels E i₀,A i)/groundMultiplicity E i₀)) := by
  classical
  have : Finite (GroundLabels E i₀) := groundLabels_finite E i₀ hG
  have hs : Summable (shiftedBoltzmann E i₀ 1) :=
    shiftedBoltzmann_summable E i₀ 1 (by simpa only [neg_one_mul] using hG)
  have hnum := tendsto_tsum_of_dominated_convergence (hs.mul_right C)
    (fun i => (shiftedBoltzmann_tendsto_groundFlag E i₀ i hmin).mul_const (A i)) (by
      filter_upwards [eventually_ge_atTop (1:ℝ)] with β hβ i
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (shiftedBoltzmann_nonneg E i₀ β i)]
      exact (mul_le_mul_of_nonneg_left (hA i) (shiftedBoltzmann_nonneg E i₀ β i)).trans
        (mul_le_mul_of_nonneg_right (shiftedBoltzmann_anti E i₀ i hmin hβ) _hC))
  have hGround : (∑' i,groundFlag E i₀ i*A i) = ∑' i : GroundLabels E i₀,A i := by
    calc
      _ = ∑' i,({i | E i=E i₀} : Set I).indicator A i := by
        apply tsum_congr
        intro i
        by_cases h : E i=E i₀ <;> simp [groundFlag,h]
      _ = _ := (tsum_subtype ({i | E i=E i₀} : Set I) A).symm
  rw [hGround] at hnum
  have hh := hnum.div (shiftedPartition_tendsto_groundMultiplicity E i₀ hmin hG)
    (groundMultiplicity_pos E i₀).ne'
  refine hh.congr (fun β=>?_ )
  unfold boundedSingleGibbs
  rw [shiftedPartition_factor E i₀ β]
  have hf (i : I) : Real.exp (-β*E i)*A i =
      Real.exp (-β*E i₀)*(shiftedBoltzmann E i₀ β i*A i) := by
    rw [shiftedBoltzmann_factor E i₀ β i,mul_assoc]
  simp_rw [hf,tsum_mul_left]
  exact (mul_div_mul_left _ _ (Real.exp_ne_zero _)).symm

/-- Any literal bounded external mark, including the physical clipped
spin–force multiplier after its path identification, can use the full
original finite-mode ground eigenspace mixture. -/
theorem original_bounded_single_gibbs_tendsto_ground (Ω : L→ℝ) (hΩ : ∀ j,0<Ω j)
    (Γ : ℝ) (g : L→ℝ) (b : HilbertBasis I ℝ (Fock L)) (E : I→ℝ)
    (hb : ∀ i,∃ u : bathDomain Ω, (u:Fock L)=b i ∧ coupled Ω hΩ Γ g u=E i • b i)
    (T : Fock L→L[ℝ] Fock L) (i₀ : I) (hmin : ∀ j,E i₀≤E j) :
    Tendsto (boundedSingleGibbs E (fun i=>⟪b i,T (b i)⟫_ℝ)) atTop
      (𝓝 ((∑' i : GroundLabels E i₀,⟪b i,T (b i)⟫_ℝ)/groundMultiplicity E i₀)) := by
  have hG := original_gibbs_summable Ω hΩ Γ g b E hb 1 zero_lt_one
  apply bounded_single_gibbs_tendsto_ground E _ i₀ hmin
    (by simpa only [neg_one_mul] using hG) (norm_nonneg T)
  intro i
  have hi := b.orthonormal.norm_eq_one i
  rw [←Real.norm_eq_abs]
  exact (norm_inner_le_norm _ _).trans (by
    rw [hi,one_mul]
    simpa only [hi,mul_one] using T.le_opNorm (b i))

end SKFock

#print axioms SKFock.bounded_single_gibbs_tendsto_ground
#print axioms SKFock.original_bounded_single_gibbs_tendsto_ground
