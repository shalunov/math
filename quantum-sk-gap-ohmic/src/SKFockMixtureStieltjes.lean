module

public import SKFockGroundMixtureGram

@[expose] public section

namespace SKFock

open MeasureTheory Set Filter
open scoped Topology BigOperators ENNReal

variable {I L : Type*} [Fintype L] [DecidableEq L]

omit [Fintype L] [DecidableEq L] in
theorem groundMixture_freq_control (E : I → ℝ) (i₀ : I)
    (hmin : ∀ i, E i₀≤E i) (hG : Summable (fun i => Real.exp (-E i))) :
    ∃ d : ℝ, 0<d ∧ (∀ p : GroundMixtureIndex E i₀, d≤mixtureFreq E i₀ p) ∧
      ∀ R : ℝ, {p : GroundMixtureIndex E i₀ | mixtureFreq E i₀ p≤R}.Finite := by
  have := groundLabels_finite E i₀ hG
  obtain ⟨d,hd,hsep⟩ := isolated_above_energy_minimum E hG i₀ hmin
  refine ⟨d,hd,fun p => hsep p.2 p.2.property,fun R => ?_⟩
  have hi : ({i : InelasticIndex E i₀ | E i≤R+E i₀} : Set (InelasticIndex E i₀)).Finite :=
    (finite_energy_sublevel_from_gibbs E hG (R+E i₀)).preimage Subtype.val_injective.injOn
  refine (Set.finite_univ.prod hi).subset fun p hp => ?_
  refine ⟨Set.mem_univ _,?_⟩
  change E p.2 ≤ R+E i₀
  exact sub_le_iff_le_add.mp hp

/-- Exact original finite-mode proper Stieltjes law of the normalized
finite *Gibbs* ground mixture. No simplicity, positive-temperature
passivity, or arbitrary replacement by a chosen eigenvector is used. -/
theorem actual_original_groundMixture_stieltjes (Ω : L → ℝ) (hΩ : ∀ j, 0<Ω j)
    (Γ : ℝ) (g : L → ℝ) (b : HilbertBasis I ℝ (Fock L)) (E : I → ℝ)
    (u : I → bathDomain Ω) (hu : ∀ i, (u i : Fock L)=b i)
    (he : ∀ i, coupled Ω hΩ Γ g (u i)=E i • b i) (i₀ : I) (hmin : ∀ j, E i₀≤E j) :
    let a := mixtureAmp E i₀ (fockEntry Ω hΩ b u)
    let S := axisCross (mixtureFreq E i₀) (a none) (a none)
    let K := fun x : ℝ => ∑ j, 2*Ω j*(g j)^2/((Ω j)^2+x)
    ∃ σ : Measure ℝ, IsFiniteMeasure σ ∧ (∀ᵐ w ∂σ, 0<w) ∧
      ∀ x, 0≤x → S x/(1+S x*K x) = ∫ w, w^2/(w^2+x) ∂σ := by
  classical
  dsimp only
  have : Countable I := occupation_hilbert_basis_countable b
  have h := original_gibbs_summable Ω hΩ Γ g b E (fun i => ⟨u i,hu i,he i⟩) 1 zero_lt_one
  have hG : Summable (fun i => Real.exp (-E i)) := by simpa only [neg_one_mul] using h
  let a := mixtureAmp E i₀ (fockEntry Ω hΩ b u)
  let w := mixtureFreq E i₀
  let c (j : L) := -Real.sqrt (2*Ω j)*g j
  let S := axisCross w (a none) (a none)
  let K (x : ℝ) := ∑ j, 2*Ω j*(g j)^2/((Ω j)^2+x)
  let F (x : ℝ) := S x/(1+S x*K x)
  obtain ⟨d,hd,hgap,hfin⟩ := groundMixture_freq_control E i₀ hmin hG
  have hnon (i : GroundMixtureIndex E i₀) : 0≤w i := hd.le.trans (hgap i)
  have hs (r s : Option L) : Summable (fun p => w p*|a r p*a s p|) :=
    original_mixture_all_entries_summable Ω hΩ Γ g b E u hu he i₀ hmin r s
  obtain ⟨σ,hσ,hσpos,hσeq⟩ :=
    original_axis_data_stieltjes w a Ω c d hd hgap hfin (fun r => hs r r)
      (fun x hx j r => original_mixture_axis_force_row Ω hΩ Γ g b E u hu he i₀ hmin r j x hx)
  have hRp (x : ℝ) (hx : 0<x) : F x = ∫ w, w^2/(w^2+x) ∂σ := by
    have hc (j : L) : (c j)^2=2*Ω j*(g j)^2 := by
      dsimp [c]
      rw [mul_pow,neg_sq,Real.sq_sqrt (mul_nonneg (by norm_num) (hΩ j).le)]
    have heq := hσeq x hx
    unfold properResponse bathDenominator bathLoading coupledSpin at heq
    simp_rw [hc] at heq
    exact heq
  have hS : Tendsto (fun n => S (zeroClock n)) atTop (𝓝 (S 0)) :=
    axisCross_tends_static w (a none) (a none) d hd hnon (fun p _ => hgap p) (hs none none)
  have hK : Tendsto (fun n => K (zeroClock n)) atTop (𝓝 (K 0)) := by
    apply tendsto_finsetSum
    intro j _
    have h₁ : (Ω j)^2+0 ≠ 0 := by simp [(hΩ j).ne']
    exact tendsto_const_nhds.div (tendsto_const_nhds.add zeroClock_tendsto) h₁
  have hS0 : 0≤S 0 := by
    apply tsum_nonneg
    intro i
    have h0 := hnon i
    rw [mul_assoc (2*w i),← pow_two]
    positivity
  have hK0 : 0≤K 0 := Finset.sum_nonneg fun j _ =>
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hΩ j).le) (sq_nonneg _)) (by positivity)
  have hD : 1+S 0*K 0 ≠ 0 :=
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hS0 hK0)).ne'
  have hF : Tendsto (fun n => F (zeroClock n)) atTop (𝓝 (F 0)) :=
    hS.div (tendsto_const_nhds.add (hS.mul hK)) hD
  have := hσ
  exact ⟨σ,hσ,hσpos,extend_stieltjes_at_zero σ hσpos F hRp hF⟩

end SKFock

#print axioms SKFock.actual_original_groundMixture_stieltjes
