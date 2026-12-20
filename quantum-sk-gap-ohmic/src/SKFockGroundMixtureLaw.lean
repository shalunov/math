module

public import SKFockGroundMixtureGram
public import SKFockBareTime

@[expose] public section

namespace SKFock

open MeasureTheory Filter Set
open scoped Topology BigOperators ENNReal

variable {I : Type*}

abbrev FullGroundTransitions (E : I → ℝ) (i₀ : I) := GroundLabels E i₀ × I

noncomputable def actualGroundSpinWeight (E : I → ℝ) (i₀ : I) (a : I → I → ℝ)
    (p : FullGroundTransitions E i₀) : ℝ := (mixtureScale E i₀*a p.1 p.2)^2

theorem actualGroundSpinWeight_summable (E : I → ℝ) (i₀ : I) (a : I → I → ℝ)
    [Finite (GroundLabels E i₀)] (hRow : ∀ i, Summable (fun j => (a i j)^2)) :
    Summable (actualGroundSpinWeight E i₀ a) := by
  apply (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
  refine ⟨fun i => ?_,summable_of_hasFiniteSupport (Set.toFinite _)⟩
  simpa only [actualGroundSpinWeight,mul_pow] using (hRow i).mul_left ((mixtureScale E i₀)^2)

noncomputable def actualGroundSpinMeasure (E : I → ℝ) (i₀ : I) (a : I → I → ℝ) : Measure ℝ :=
  SKJointKMS.atoms (actualGroundSpinWeight E i₀ a) (fun p => E p.2-E i₀)

theorem actualGroundSpinMeasure_finite (E : I → ℝ) (i₀ : I) (a : I → I → ℝ)
    [Finite (GroundLabels E i₀)] (hRow : ∀ i, Summable (fun j => (a i j)^2)) :
    IsFiniteMeasure (actualGroundSpinMeasure E i₀ a) :=
  SKJointKMS.atoms_isFinite _ _ (fun _ => sq_nonneg _)
    (actualGroundSpinWeight_summable E i₀ a hRow)

theorem actualGroundSpinMeasure_support (E : I → ℝ) (i₀ : I) (a : I → I → ℝ) [Countable I]
    (hmin : ∀ i, E i₀≤E i) :
    ∀ᵐ w ∂actualGroundSpinMeasure E i₀ a, 0≤w :=
  SKJointKMS.atoms_nonnegative _ _ (fun p => sub_nonneg.mpr (hmin p.2))

theorem actualGroundSpinMeasure_apply_test (E : I → ℝ) (i₀ : I) (a : I → I → ℝ)
    [Countable I] [Finite (GroundLabels E i₀)] (hRow : ∀ i, Summable (fun j => (a i j)^2))
    (φ : ℝ → ℝ) (B : ℝ) (hB : ∀ j, ‖φ (E j-E i₀)‖≤B) :
    (∫ w, φ w ∂actualGroundSpinMeasure E i₀ a) =
      (∑' i : GroundLabels E i₀, ∑' j, (a i j)^2*φ (E j-E i₀))/groundMultiplicity E i₀ := by
  let p (q : FullGroundTransitions E i₀) := actualGroundSpinWeight E i₀ a q
  let ω (q : FullGroundTransitions E i₀) := E q.2-E i₀
  have hm := actualGroundSpinWeight_summable E i₀ a hRow
  have hsum : Summable (fun q => p q*‖φ (ω q)‖) :=
    (hm.mul_right B).of_nonneg_of_le (fun _ => mul_nonneg (sq_nonneg _) (norm_nonneg _))
      (fun q => mul_le_mul_of_nonneg_left (hB q.2) (sq_nonneg _))
  have hs : Summable (fun q => p q*φ (ω q)) := by
    apply Summable.of_norm
    simpa only [norm_mul,Real.norm_of_nonneg (show 0≤p _ from sq_nonneg _)] using hsum
  unfold actualGroundSpinMeasure
  rw [SKJointKMS.atoms_integral (actualGroundSpinWeight E i₀ a) _ (fun _ => sq_nonneg _) hsum]
  have he (q : FullGroundTransitions E i₀) :
      p q*φ (ω q) = (groundMultiplicity E i₀)⁻¹ * ((a q.1 q.2)^2*φ (E q.2-E i₀)) := by
    dsimp [p,ω,actualGroundSpinWeight]
    rw [mul_pow,mixtureScale_sq,mul_assoc]
  change (∑' q, p q*φ (ω q)) = _
  rw [hs.tsum_prod,div_eq_mul_inv,mul_comm,← tsum_mul_left]
  apply tsum_congr
  intro i
  rw [← tsum_mul_left]
  exact tsum_congr (fun j => he (i,j))

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- The actual original Gibbs normalized spin lag tends to the literal
finite ground spectral measure, *including* the zero transition mass.
The state is the uniform ground-space Gibbs projection, not a selected
pure state. Time is fixed, and this is spectral algebra only. -/
theorem original_fock_gibbs_cold_spin_law (Ω : L → ℝ) (hΩ : ∀ j, 0<Ω j)
    (Γ : ℝ) (g : L → ℝ) (b : HilbertBasis I ℝ (Fock L)) (E : I → ℝ)
    (u : I → bathDomain Ω) (hu : ∀ i, (u i : Fock L)=b i)
    (he : ∀ i, coupled Ω hΩ Γ g (u i)=E i • b i) (i₀ : I) (hmin : ∀ j, E i₀≤E j)
    {t : ℝ} (ht : 0≤t) :
    let a := fockEntry Ω hΩ b u none
    Tendsto (fun β => trueGibbsLag E (fun i j => (a i j)^2) β t)
      atTop (𝓝 (∫ w, Real.exp (-w*t) ∂actualGroundSpinMeasure E i₀ a)) := by
  dsimp only
  let a := fockEntry Ω hΩ b u none
  let G (i j : I) := (a i j)^2
  have : Countable I := occupation_hilbert_basis_countable b
  have hGibbs := original_gibbs_summable Ω hΩ Γ g b E (fun i => ⟨u i,hu i,he i⟩) 1 zero_lt_one
  have hGibbs' : Summable (fun i => Real.exp (-E i)) := by simpa only [neg_one_mul] using hGibbs
  have := groundLabels_finite E i₀ hGibbs'
  have hRow (i : I) : Summable (fun j => (a i j)^2) := (fockEntry_l2 Ω hΩ b u none i).1
  have hs := shifted_one_gram_abs_summable E i₀ G (by
    refine (exact_fock_entry_edge_moment Ω hΩ Γ g b E u hu he 1 zero_lt_one none).congr fun p => ?_
    change SKJointKMS.edge 1 (E p.1) (E p.2)*(a p.1 p.2)^2 =
      SKJointKMS.edge 1 (E p.1) (E p.2)*|(a p.1 p.2)^2|
    rw [abs_of_nonneg (sq_nonneg (a p.1 p.2))])
  have hL := trueGibbsLag_tendsto_groundMixture E i₀ G hmin ht hGibbs' hs
  rw [groundMixtureLag_groundLabels E i₀ G hmin ht hs] at hL
  have heq := actualGroundSpinMeasure_apply_test E i₀ a hRow (fun w => Real.exp (-w*t)) 1
    (fun j => by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _),Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr (hmin j))) ht)
  rw [heq]
  convert hL using 3
  apply tsum_congr
  intro i
  apply tsum_congr
  intro j
  simp only [G,shiftedBoltzmann]
  rw [show (-(E j-E i₀)*t) = -t*(E j-E i₀) by ring,mul_comm]

end SKFock

#print axioms SKFock.actualGroundSpinMeasure_apply_test
#print axioms SKFock.original_fock_gibbs_cold_spin_law
