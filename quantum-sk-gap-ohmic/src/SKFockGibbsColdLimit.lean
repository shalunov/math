module

public import SKGroundGibbsWeights

@[expose] public section

namespace SKFock

open Filter
open scoped Topology BigOperators

universe u
variable {I : Type u}

noncomputable def trueGibbsLag (E : I → ℝ) (G : I → I → ℝ) (β t : ℝ) : ℝ :=
  (∑' p : I×I, SKJointKMS.raw β t E G p)/fockPartition β E

noncomputable def groundMixtureLag (E : I → ℝ) (i₀ : I) (G : I → I → ℝ) (t : ℝ) : ℝ :=
  (∑' p : I×I, groundFlag E i₀ p.1*shiftedBoltzmann E i₀ t p.2*G p.1 p.2) /
    groundMultiplicity E i₀

theorem trueGibbsLag_shift (E : I → ℝ) (i₀ : I) (G : I → I → ℝ) (β t : ℝ) :
    trueGibbsLag E G β t =
    (∑' p : I×I, shiftedBoltzmann E i₀ (β-t) p.1*shiftedBoltzmann E i₀ t p.2*G p.1 p.2) /
      shiftedPartition E i₀ β := by
  have hg (p : I×I) : SKJointKMS.raw β t E G p =
      Real.exp (-β*E i₀) *
        (shiftedBoltzmann E i₀ (β-t) p.1*shiftedBoltzmann E i₀ t p.2*G p.1 p.2) := by
    unfold SKJointKMS.raw SKJointKMS.heat shiftedBoltzmann
    rw [← mul_assoc,← mul_assoc,← Real.exp_add,← Real.exp_add]
    congr 2
    ring
  unfold trueGibbsLag
  simp_rw [hg,tsum_mul_left]
  rw [shiftedPartition_factor E i₀ β]
  exact mul_div_mul_left _ _ (Real.exp_ne_zero _)

theorem shifted_one_gram_abs_summable (E : I → ℝ) (i₀ : I) (G : I → I → ℝ)
    (h : Summable (fun p : I×I => SKJointKMS.edge 1 (E p.1) (E p.2)*|G p.1 p.2|)) :
    Summable (fun p : I×I => shiftedBoltzmann E i₀ 1 p.1*|G p.1 p.2|) := by
  refine (h.mul_left (2*Real.exp (E i₀))).of_nonneg_of_le
    (fun p => mul_nonneg (Real.exp_nonneg _) (abs_nonneg _)) fun p => ?_
  have h₁ : shiftedBoltzmann E i₀ 1 p.1 = Real.exp (E i₀)*Real.exp (-E p.1) := by
    unfold shiftedBoltzmann
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h₁]
  unfold SKJointKMS.edge
  have h₂ : 0≤Real.exp (E i₀)*Real.exp (-E p.2)*|G p.1 p.2| := by positivity
  simp only [neg_one_mul]
  linarith only [h₂]

theorem groundFlag_nonneg (E : I → ℝ) (i₀ i : I) :
    0 ≤ groundFlag E i₀ i := by unfold groundFlag; split <;> norm_num

theorem groundFlag_le_shifted (E : I → ℝ) (i₀ i : I) (β : ℝ) :
    groundFlag E i₀ i ≤ shiftedBoltzmann E i₀ β i := by
  by_cases h : E i=E i₀
  · simp [groundFlag,shiftedBoltzmann,h]
  · simpa only [groundFlag,if_neg h] using shiftedBoltzmann_nonneg E i₀ β i

theorem shifted_nonnegative_lag_le_one (E : I → ℝ) (i₀ i : I)
    (hmin : ∀ j, E i₀≤E j) {t : ℝ} (ht : 0≤t) :
    shiftedBoltzmann E i₀ t i ≤ 1 := by
  have hh := shiftedBoltzmann_anti E i₀ i hmin ht
  simpa only [shiftedBoltzmann,neg_zero,zero_mul,Real.exp_zero] using hh

theorem groundMixtureLag_abs_summable (E : I → ℝ) (i₀ : I) (G : I → I → ℝ)
    (hmin : ∀ j, E i₀≤E j) {t : ℝ} (ht : 0≤t)
    (h : Summable (fun p : I×I => shiftedBoltzmann E i₀ 1 p.1*|G p.1 p.2|)) :
    Summable (fun p : I×I => |groundFlag E i₀ p.1*shiftedBoltzmann E i₀ t p.2*G p.1 p.2|) := by
  refine h.of_nonneg_of_le (fun _ => abs_nonneg _) fun p => ?_
  rw [abs_mul,abs_of_nonneg (mul_nonneg (groundFlag_nonneg E i₀ p.1) (shiftedBoltzmann_nonneg E i₀ t p.2))]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  exact (mul_le_of_le_one_right (groundFlag_nonneg E i₀ p.1)
    (shifted_nonnegative_lag_le_one E i₀ p.2 hmin ht)).trans (groundFlag_le_shifted E i₀ p.1 1)

theorem trueGibbsLag_tendsto_groundMixture (E : I → ℝ) (i₀ : I) (G : I → I → ℝ)
    (hmin : ∀ j, E i₀≤E j) {t : ℝ} (ht : 0≤t)
    (hGibbs : Summable (fun i => Real.exp (-E i)))
    (hG : Summable (fun p : I×I => shiftedBoltzmann E i₀ 1 p.1*|G p.1 p.2|)) :
    Tendsto (fun β => trueGibbsLag E G β t) atTop (𝓝 (groundMixtureLag E i₀ G t)) := by
  have := groundLabels_finite E i₀ hGibbs
  let s (β : ℝ) (p : I×I) := shiftedBoltzmann E i₀ (β-t) p.1*
    shiftedBoltzmann E i₀ t p.2*G p.1 p.2
  let g (p : I×I) := groundFlag E i₀ p.1*shiftedBoltzmann E i₀ t p.2*G p.1 p.2
  have htime : Tendsto (fun β : ℝ => β-t) atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [eventually_ge_atTop (b+t)] with β hβ
    linarith
  have hs (p : I×I) : Tendsto (fun β => s β p) atTop (𝓝 (g p)) :=
    (((shiftedBoltzmann_tendsto_groundFlag E i₀ p.1 hmin).comp htime).mul_const _).mul_const _
  have hb : ∀ᶠ β in atTop, ∀ p, ‖s β p‖ ≤ shiftedBoltzmann E i₀ 1 p.1*|G p.1 p.2| := by
    filter_upwards [eventually_ge_atTop (1+t)] with β hβ p
    dsimp only [s]
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg
      (mul_nonneg (shiftedBoltzmann_nonneg E i₀ (β-t) p.1)
        (shiftedBoltzmann_nonneg E i₀ t p.2))]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact (mul_le_of_le_one_right (Real.exp_nonneg _)
      (shifted_nonnegative_lag_le_one E i₀ p.2 hmin ht)).trans
        (shiftedBoltzmann_anti E i₀ p.1 hmin (by linarith))
  have hsum := tendsto_tsum_of_dominated_convergence hG hs hb
  have hh := hsum.div (shiftedPartition_tendsto_groundMultiplicity E i₀ hmin hGibbs)
    (groundMultiplicity_pos E i₀).ne'
  exact hh.congr (fun β => (trueGibbsLag_shift E i₀ G β t).symm)

theorem groundMixtureLag_groundLabels (E : I → ℝ) (i₀ : I) (G : I → I → ℝ)
    (hmin : ∀ j, E i₀≤E j) {t : ℝ} (ht : 0≤t)
    (hG : Summable (fun p : I×I => shiftedBoltzmann E i₀ 1 p.1*|G p.1 p.2|)) :
    groundMixtureLag E i₀ G t =
      (∑' i : GroundLabels E i₀, ∑' j, shiftedBoltzmann E i₀ t j*G i j) /
        groundMultiplicity E i₀ := by
  classical
  have hAbs := groundMixtureLag_abs_summable E i₀ G hmin ht hG
  have hs : Summable (fun p : I×I => groundFlag E i₀ p.1*shiftedBoltzmann E i₀ t p.2*G p.1 p.2) :=
    Summable.of_norm (by simpa only [Real.norm_eq_abs] using hAbs)
  unfold groundMixtureLag
  rw [hs.tsum_prod]
  congr 1
  let f (i : I) := ∑' j, shiftedBoltzmann E i₀ t j*G i j
  calc
    _ = ∑' i, ({i | E i=E i₀} : Set I).indicator f i := by
      apply tsum_congr
      intro i
      by_cases hi : E i=E i₀
      · rw [Set.indicator_of_mem (show i ∈ {i | E i=E i₀} from hi)]
        simp only [groundFlag,hi,if_true,one_mul,f]
      · rw [Set.indicator_of_notMem (show i ∉ {i | E i=E i₀} from hi)]
        simp only [groundFlag,if_neg hi,zero_mul,tsum_zero]
    _ = _ := (tsum_subtype ({i | E i=E i₀} : Set I) f).symm

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- The actual original normalized signed KMS trace converges at fixed
physical lag to the normalized equal mixture of *all* minimizing
eigenvectors. This is an energy-frame theorem, not a Mehler path claim. -/
theorem original_fock_gibbs_cold_signed (Ω : L → ℝ) (hΩ : ∀ j, 0<Ω j)
    (Γ : ℝ) (g : L → ℝ) (b : HilbertBasis I ℝ (Fock L)) (E : I → ℝ)
    (u : I → bathDomain Ω) (hu : ∀ i, (u i : Fock L)=b i)
    (he : ∀ i, coupled Ω hΩ Γ g (u i)=E i • b i) (i₀ : I) (hmin : ∀ j, E i₀≤E j)
    (r s : Option L) {t : ℝ} (ht : 0≤t) :
    let a := fockEntry Ω hΩ b u
    let G := SKJointKMS.mixedGram a r s
    Tendsto (fun β => SKJointKMS.signedTest
      (SKJointKMS.mixedMass β (fockPartition β E) E a r s)
        (SKJointKMS.frequency E) (SKJointKMS.fold β t))
      atTop (𝓝 ((∑' i : GroundLabels E i₀, ∑' j, shiftedBoltzmann E i₀ t j*G i j) /
        groundMultiplicity E i₀)) := by
  dsimp only
  let a := fockEntry Ω hΩ b u
  let G := SKJointKMS.mixedGram a r s
  have : Countable I := occupation_hilbert_basis_countable b
  have hβ₁ := original_gibbs_summable Ω hΩ Γ g b E (fun i => ⟨u i,hu i,he i⟩) 1 zero_lt_one
  have hβ : Summable (fun i => Real.exp (-E i)) := by simpa only [neg_one_mul] using hβ₁
  have hs := shifted_one_gram_abs_summable E i₀ G
    (SKJointKMS.mixed_edge_abs_summable 1 E a r s
      (exact_fock_entry_edge_moment Ω hΩ Γ g b E u hu he 1 zero_lt_one))
  rw [← groundMixtureLag_groundLabels E i₀ G hmin ht hs]
  refine (trueGibbsLag_tendsto_groundMixture E i₀ G hmin ht hβ hs).congr' ?_
  filter_upwards [eventually_ge_atTop (1+t)] with β hβt
  exact (original_fock_signed_kms Ω hΩ Γ g b E u hu he β t (by linarith) ht
    (by linarith) r s).symm

end SKFock

#print axioms SKFock.trueGibbsLag_tendsto_groundMixture
#print axioms SKFock.original_fock_gibbs_cold_signed
