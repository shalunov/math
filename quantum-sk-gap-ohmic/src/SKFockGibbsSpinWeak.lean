module

public import SKFockGroundMixtureLaw
public import Mathlib.MeasureTheory.Measure.FiniteMeasure

@[expose] public section

namespace SKFock

open Filter MeasureTheory Set
open scoped Topology ENNReal BoundedContinuousFunction

variable {I : Type*}

noncomputable def actualThermalSpinWeight (β : ℝ) (E : I → ℝ) (a : I → I → ℝ) (p : I×I) : ℝ :=
  SKJointKMS.edge β (E p.1) (E p.2)*(a p.1 p.2)^2/fockPartition β E

noncomputable def actualThermalSpinMeasure (β : ℝ) (E : I → ℝ) (a : I → I → ℝ) : Measure ℝ :=
  SKJointKMS.atoms (actualThermalSpinWeight β E a) (SKJointKMS.frequency E)

theorem actualThermalSpinMeasure_finite (β : ℝ) (E : I → ℝ) (a : I → I → ℝ)
    (hZ : 0<fockPartition β E) (h : Summable (fun p : I×I =>
    SKJointKMS.edge β (E p.1) (E p.2)*(a p.1 p.2)^2)) :
    IsFiniteMeasure (actualThermalSpinMeasure β E a) :=
  SKJointKMS.atoms_isFinite _ _ (fun _ => div_nonneg (mul_nonneg (SKJointKMS.edge_nonneg ..)
    (sq_nonneg _)) hZ.le) (h.div_const _)

theorem actualThermalSpin_test_eq_trueGibbs (β : ℝ) (hβ : 0<β) (E : I → ℝ)
    [Countable I] (a : I → I → ℝ) (hA : ∀ i j, a i j=a j i)
    (hZ : 0<fockPartition β E)
    (hs : Summable (fun p : I×I => SKJointKMS.edge β (E p.1) (E p.2)*(a p.1 p.2)^2))
    (φ : ℝ →ᵇ ℝ) :
    (∫ w, φ w ∂actualThermalSpinMeasure β E a) =
      trueGibbsLag E (fun i j => (a i j)^2*φ |E j-E i|) β 0 := by
  let M (p : I×I) := actualThermalSpinWeight β E a p
  let G (i j : I) := (a i j)^2*φ |E j-E i|
  have hG : ∀ i j, G i j=G j i := by
    intro i j
    dsimp [G]
    rw [hA i j,abs_sub_comm]
  have hM0 (p : I×I) : 0≤M p :=
    div_nonneg (mul_nonneg (SKJointKMS.edge_nonneg ..) (sq_nonneg _)) hZ.le
  have hsm : Summable (fun p => M p*‖φ (SKJointKMS.frequency E p)‖) :=
    ((hs.div_const (fockPartition β E)).mul_right ‖φ‖).of_nonneg_of_le
      (fun p => mul_nonneg (hM0 p) (norm_nonneg _))
      (fun p => mul_le_mul_of_nonneg_left (φ.norm_coe_le_norm _) (hM0 p))
  have hsg : Summable (fun p : I×I => SKJointKMS.edge β (E p.1) (E p.2)*|G p.1 p.2|) := by
    refine (hs.mul_right ‖φ‖).of_nonneg_of_le (fun _ => mul_nonneg (SKJointKMS.edge_nonneg ..) (abs_nonneg _))
      (fun p => ?_)
    dsimp only [G]
    rw [abs_mul,abs_of_nonneg (sq_nonneg (a p.1 p.2)),← mul_assoc]
    exact mul_le_mul_of_nonneg_left (φ.norm_coe_le_norm _) (by positivity [SKJointKMS.edge_nonneg β (E p.1) (E p.2)])
  unfold actualThermalSpinMeasure trueGibbsLag
  rw [SKJointKMS.atoms_integral _ _ hM0 hsm,
    SKJointKMS.raw_tsum_fold le_rfl hβ.le E G hG hsg, ← tsum_div_const]
  have hf (w : ℝ) : SKJointKMS.fold β 0 w=1 := by
    unfold SKJointKMS.fold
    simp only [neg_zero,zero_mul,Real.exp_zero,sub_zero]
    exact div_self (by positivity)
  apply tsum_congr
  intro p
  rw [hf,mul_one]
  dsimp only [M,G,actualThermalSpinWeight,SKJointKMS.edgeMass,SKJointKMS.frequency]
  ring

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- Every bounded continuous spectral test converges from the literal
finite-temperature spin response to the actual full ground-mixture
spectral law. In particular, no atom at zero is discarded in this limit. -/
theorem original_fock_gibbs_spin_weak_tests (Ω : L → ℝ) (hΩ : ∀ j, 0<Ω j)
    (Γ : ℝ) (g : L → ℝ) (b : HilbertBasis I ℝ (Fock L)) (E : I → ℝ)
    (u : I → bathDomain Ω) (hu : ∀ i, (u i : Fock L)=b i)
    (he : ∀ i, coupled Ω hΩ Γ g (u i)=E i • b i) (i₀ : I) (hmin : ∀ j, E i₀≤E j)
    (φ : ℝ →ᵇ ℝ) :
    let a := fockEntry Ω hΩ b u none
    Tendsto (fun β => ∫ w, φ w ∂actualThermalSpinMeasure β E a)
      atTop (𝓝 (∫ w, φ w ∂actualGroundSpinMeasure E i₀ a)) := by
  dsimp only
  let a := fockEntry Ω hΩ b u none
  let G (i j : I) := (a i j)^2*φ |E j-E i|
  have : Countable I := occupation_hilbert_basis_countable b
  have hGibbs := original_gibbs_summable Ω hΩ Γ g b E (fun i => ⟨u i,hu i,he i⟩) 1 zero_lt_one
  have hGibbs' : Summable (fun i => Real.exp (-E i)) := by simpa only [neg_one_mul] using hGibbs
  have := groundLabels_finite E i₀ hGibbs'
  have hm := exact_fock_entry_edge_moment Ω hΩ Γ g b E u hu he 1 zero_lt_one none
  have hsg : Summable (fun p : I×I => SKJointKMS.edge 1 (E p.1) (E p.2)*|G p.1 p.2|) := by
    refine (hm.mul_right ‖φ‖).of_nonneg_of_le (fun _ => mul_nonneg (SKJointKMS.edge_nonneg ..) (abs_nonneg _))
      (fun p => ?_)
    change SKJointKMS.edge 1 (E p.1) (E p.2)*|(a p.1 p.2)^2 * φ (|E p.2-E p.1|)| ≤ _
    rw [abs_mul,abs_of_nonneg (sq_nonneg (a p.1 p.2)),← mul_assoc]
    exact mul_le_mul_of_nonneg_left (φ.norm_coe_le_norm _) (by positivity [SKJointKMS.edge_nonneg 1 (E p.1) (E p.2)])
  have hs := shifted_one_gram_abs_summable E i₀ G hsg
  have hT := trueGibbsLag_tendsto_groundMixture E i₀ G hmin (t := 0) le_rfl hGibbs' hs
  have hRow (i : I) : Summable (fun j => (a i j)^2) := (fockEntry_l2 Ω hΩ b u none i).1
  have heq := actualGroundSpinMeasure_apply_test E i₀ a hRow φ ‖φ‖ (fun j => φ.norm_coe_le_norm _)
  rw [heq]
  have hL : groundMixtureLag E i₀ G 0 =
      (∑' i : GroundLabels E i₀, ∑' j, (a i j)^2*φ (E j-E i₀))/groundMultiplicity E i₀ := by
    rw [groundMixtureLag_groundLabels E i₀ G hmin le_rfl hs]
    congr 1
    apply tsum_congr
    intro i
    apply tsum_congr
    intro j
    simp only [shiftedBoltzmann,neg_zero,zero_mul,Real.exp_zero,one_mul,G,i.property,
      abs_of_nonneg (sub_nonneg.mpr (hmin j))]
  rw [hL] at hT
  refine hT.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hb
  exact (actualThermalSpin_test_eq_trueGibbs β hb E a (fockEntry_symm Ω hΩ b u hu none)
    (fockPartition_pos Ω hΩ Γ g b E u hu he β hb)
    (exact_fock_entry_edge_moment Ω hΩ Γ g b E u hu he β hb none) φ).symm

end SKFock

#print axioms SKFock.original_fock_gibbs_spin_weak_tests
