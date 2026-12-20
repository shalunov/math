module

public import SKFockConstructiveStieltjes

@[expose] public section

namespace SKFock

open MeasureTheory
open scoped BigOperators ENNReal

variable {L I : Type*} [Fintype L] [DecidableEq L]

abbrev InelasticIndex (ell : I → ℝ) (i₀ : I) := {i : I // ell i₀ < ell i}

theorem axisCross_restrict_inelastic (ell : I → ℝ) (i₀ : I) (hmin : ∀ i, ell i₀ ≤ ell i)
    (a b : I → ℝ) (x : ℝ) :
    axisCross (I := InelasticIndex ell i₀) (fun i => ell i - ell i₀) (fun i => a i) (fun i => b i) x =
      axisCross (fun i => ell i - ell i₀) a b x := by
  let f : I → ℝ := fun i => 2 * (ell i-ell i₀) * a i * b i / ((ell i-ell i₀)^2+x)
  change (∑' i : InelasticIndex ell i₀, f i) = ∑' i, f i
  calc
    _ = ∑' i, ({i | ell i₀ < ell i} : Set I).indicator f i :=
      tsum_subtype ({i | ell i₀ < ell i} : Set I) f
    _ = _ := by
      apply tsum_congr
      intro i
      by_cases h : i ∈ {i | ell i₀ < ell i}
      · exact Set.indicator_of_mem h _
      · rw [Set.indicator_of_notMem h]
        have hz : ell i = ell i₀ := (le_of_not_gt h).antisymm (hmin i)
        simp [f, hz]

/-- Original finite-mode ground oscillator cutoff admits a true positive
Stieltjes representing measure, obtained from its actual spectral rows by
a bounded compact Hilbert short. No measure hypothesis is supplied by caller. -/
theorem actual_original_finite_ground_stieltjes (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j)
    (Γ : ℝ) (g : L → ℝ) (b : HilbertBasis I ℝ (Fock L)) (ell : I → ℝ)
    (u : I → bathDomain Ω) (hu : ∀ i, (u i : Fock L) = b i)
    (he : ∀ i, coupled Ω hΩ Γ g (u i) = ell i • b i) (i₀ : I)
    (hmin : ∀ i, ell i₀ ≤ ell i) :
    ∃ σ : Measure ℝ, IsFiniteMeasure σ ∧ (∀ᵐ t ∂σ, 0 < t) ∧
      ∀ x : ℝ, 0 < x →
        let S := axisCross (fun i => ell i - ell i₀)
          (fun i => fockEntry Ω hΩ b u none i₀ i) (fun i => fockEntry Ω hΩ b u none i₀ i) x
        S / (1 + S * (∑ j, 2 * Ω j * (g j)^2 / ((Ω j)^2+x))) =
          ∫ t, t^2/(t^2+x) ∂σ := by
  classical
  have : Countable I := occupation_hilbert_basis_countable b
  let J := InelasticIndex ell i₀
  let w (i : J) := ell i - ell i₀
  let a (r : Option L) (i : J) := fockEntry Ω hΩ b u r i₀ i
  let c (j : L) := -Real.sqrt (2 * Ω j) * g j
  have hβ := original_gibbs_summable Ω hΩ Γ g b ell (fun i => ⟨u i, hu i, he i⟩)
    1 (zero_lt_one : (0 : ℝ) < 1)
  have hβ₁ : Summable (fun i => Real.exp (-ell i)) := by simpa using hβ
  obtain ⟨d, hd, hsep⟩ := isolated_above_energy_minimum ell hβ₁ i₀ hmin
  have hw (i : J) : d ≤ w i := hsep i i.property
  have hfin (T : ℝ) : {i : J | w i ≤ T}.Finite := by
    apply ((finite_energy_sublevel_from_gibbs ell hβ₁ (T+ell i₀)).preimage
      (Subtype.val_injective.injOn : Set.InjOn (fun i : J => (i : I)) _)).subset
    intro i hi
    change ell (i : I) - ell i₀ ≤ T at hi
    change ell (i : I) ≤ T + ell i₀
    linarith
  have hm (r : Option L) : Summable (fun i : J => w i * |a r i * a r i|) :=
    (original_observed_weighted_entry_abs Ω hΩ Γ g b ell u hu he i₀ hmin r r).comp_injective
      Subtype.val_injective
  have ha (x : ℝ) (r s : Option L) : axisCross w (a r) (a s) x =
      axisCross (fun i => ell i - ell i₀) (fun i => fockEntry Ω hΩ b u r i₀ i)
        (fun i => fockEntry Ω hΩ b u s i₀ i) x :=
    axisCross_restrict_inelastic ell i₀ hmin _ _ x
  have hr (x : ℝ) (hx : 0 < x) (j : L) (r : Option L) :
      ((Ω j)^2+x) * axisCross w (a (some j)) (a r) x =
        c j * axisCross w (a none) (a r) x + (if r = some j then 1 else 0) := by
    rw [ha x (some j) r, ha x none r]
    exact original_axis_force_row Ω hΩ Γ g b ell u hu he i₀ hmin r j x hx
  obtain ⟨σ, hσ, hpos, hrep⟩ := original_axis_data_stieltjes w a Ω c d hd hw hfin hm hr
  refine ⟨σ, hσ, hpos, ?_⟩
  intro x hx
  dsimp only
  have hc (j : L) : (c j)^2 = 2 * Ω j * (g j)^2 := by
    dsimp [c]
    rw [mul_pow, neg_sq, Real.sq_sqrt (mul_nonneg (by norm_num) (hΩ j).le)]
  have hf := hrep x hx
  unfold properResponse bathDenominator coupledSpin bathLoading at hf
  simp_rw [hc] at hf
  rw [ha] at hf
  exact hf

end SKFock

#print axioms SKFock.axisCross_restrict_inelastic
#print axioms SKFock.actual_original_finite_ground_stieltjes
