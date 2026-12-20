module

public import SKFockMixtureStieltjes
public import SKFockGibbsGroundElastic
public import SKFockCanonicalRemoval

@[expose] public section

namespace SKFock

open MeasureTheory Filter Set
open scoped Topology BigOperators ENNReal

variable {I L : Type*} [Fintype L] [DecidableEq L]

/-- Exact all-axis matching of the actual inelastic Gram rows to the literal
full finite Gibbs ground law. Elastic transitions can be kept in the
underlying spectral measure: the physical axis test vanishes at zero. -/
theorem actual_mix_spin_measure_axis (Ω : L → ℝ) (hΩ : ∀ j, 0<Ω j)
    (Γ : ℝ) (g : L → ℝ) (b : HilbertBasis I ℝ (Fock L)) (E : I → ℝ)
    (u : I → bathDomain Ω) (hu : ∀ i, (u i : Fock L)=b i)
    (he : ∀ i, coupled Ω hΩ Γ g (u i)=E i • b i) (i₀ : I) (hmin : ∀ j, E i₀≤E j)
    (x : ℝ) (hx : 0≤x) :
    let a := fockEntry Ω hΩ b u
    let ν := actualGroundSpinMeasure E i₀ (a none)
    let A := mixtureAmp E i₀ a none
    selfBathAxis ν x = axisCross (mixtureFreq E i₀) A A x := by
  classical
  dsimp only
  let a := fockEntry Ω hΩ b u
  let ν := actualGroundSpinMeasure E i₀ (a none)
  let A := mixtureAmp E i₀ a none
  let w := mixtureFreq E i₀
  have : Countable I := occupation_hilbert_basis_countable b
  have hG := original_gibbs_summable Ω hΩ Γ g b E (fun i => ⟨u i,hu i,he i⟩) 1 zero_lt_one
  have hG' : Summable (fun i => Real.exp (-E i)) := by simpa only [neg_one_mul] using hG
  have := groundLabels_finite E i₀ hG'
  obtain ⟨d,hd,hgap⟩ := isolated_above_energy_minimum E hG' i₀ hmin
  have hrow (i : I) : Summable (fun j => (a none i j)^2) := (fockEntry_l2 Ω hΩ b u none i).1
  have hcap (j : I) : ‖bareKernel x (E j-E i₀)‖≤2/d := by
    rcases (hmin j).eq_or_lt with he|he
    · rw [← he,sub_self]
      simp only [bareKernel,mul_zero,zero_div,norm_zero]
      positivity
    · have hgt := sub_pos.mpr he
      rw [Real.norm_of_nonneg (bareKernel_pos x _ hx hgt)]
      exact (bareKernel_le x _ hx hgt).trans (div_le_div_of_nonneg_left (by norm_num) hd (hgap j he))
  have hsa : Summable (fun p : GroundMixtureIndex E i₀ => (A p)^2) := by
    apply (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
    refine ⟨fun j => ?_,summable_of_hasFiniteSupport (Set.toFinite _)⟩
    have h := (hrow j).comp_injective
      (Subtype.val_injective : Function.Injective (Subtype.val : InelasticIndex E i₀ → I))
    simpa only [A,mixtureAmp,mul_pow,Function.comp_apply] using h.mul_left ((mixtureScale E i₀)^2)
  have hs : Summable (fun p : GroundMixtureIndex E i₀ => 2*w p*A p*A p/((w p)^2+x)) := by
    apply Summable.of_norm_bounded (hsa.mul_right (2/d))
    intro p
    have ht : 2*w p*A p*A p/((w p)^2+x)=(A p)^2*bareKernel x (w p) := by unfold bareKernel; ring
    rw [ht,norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hcap p.2) (sq_nonneg _)
  change (∫ z, bareKernel x z ∂ν) = axisCross w A A x
  rw [show ν = actualGroundSpinMeasure E i₀ (a none) from rfl,
    actualGroundSpinMeasure_apply_test E i₀ (a none) hrow (bareKernel x) (2/d) hcap]
  unfold axisCross
  rw [hs.tsum_prod,div_eq_mul_inv,mul_comm,← tsum_mul_left]
  apply tsum_congr
  intro k
  have heq (j : I) : (a none k j)^2*bareKernel x (E j-E i₀) =
      {j | E i₀<E j}.indicator (fun i => (a none k i)^2*bareKernel x (E i-E i₀)) j := by
    by_cases hj : E i₀<E j
    · exact (indicator_of_mem (show j∈({i | E i₀<E i} : Set I) from hj)
        (fun i : I => (a none k i)^2*bareKernel x (E i-E i₀))).symm
    · rw [indicator_of_notMem (show j∉({i | E i₀<E i} : Set I) from hj),
        show E j=E i₀ from (le_of_not_gt hj).antisymm (hmin j),sub_self]
      simp [bareKernel]
  have hsum : (∑' j, (a none k j)^2*bareKernel x (E j-E i₀)) =
      ∑' j : InelasticIndex E i₀, (a none k j)^2*bareKernel x (E j-E i₀) := by
    calc
      _ = ∑' j, ({j | E i₀<E j} : Set I).indicator
        (fun i => (a none k i)^2*bareKernel x (E i-E i₀)) j := tsum_congr heq
      _ = _ := (tsum_subtype ({j | E i₀<E j} : Set I)
        (fun i => (a none k i)^2*bareKernel x (E i-E i₀))).symm
  rw [hsum]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro j
  dsimp only [A,w,mixtureAmp,mixtureFreq,bareKernel]
  have hSq := mixtureScale_sq E i₀
  linear_combination -(2*(E j-E i₀)*(a none k j)^2/((E j-E i₀)^2+x))*hSq

/-- Concrete finite Gibbs ground-spectrum client of the original proper
removal. The finite oscillator force law is constructed from the exact
unbounded Hamiltonian. Only the connected full-lag integrability and
the literal bare-covariance normalization are external physics inputs. -/
theorem actual_mix_spin_removal (Ω : L → ℝ) (hΩ : ∀ j, 0<Ω j)
    (Γ : ℝ) (g : L → ℝ) (b : HilbertBasis I ℝ (Fock L)) (E : I → ℝ)
    (u : I → bathDomain Ω) (hu : ∀ i, (u i : Fock L)=b i)
    (he : ∀ i, coupled Ω hΩ Γ g (u i)=E i • b i) (i₀ : I) (hmin : ∀ j, E i₀≤E j)
    (K : ℝ → ℝ) (hK : ∀ s, Transfer.mc (Transfer.dm K) s =
      ∑ j, 2*Ω j*(g j)^2/((Ω j)^2+s^2))
    (hInt : Integrable (Passive.line (actualGroundSpinMeasure E i₀ (fockEntry Ω hΩ b u none)))) :
    ∃ σ : Measure ℝ, IsFiniteMeasure σ ∧ Transfer.Removal
      (fun _ : Unit => Passive.line (actualGroundSpinMeasure E i₀ (fockEntry Ω hΩ b u none)))
      K (fun _ => σ) := by
  let a := fockEntry Ω hΩ b u none
  let ν := actualGroundSpinMeasure E i₀ a
  have : Countable I := occupation_hilbert_basis_countable b
  have hG := original_gibbs_summable Ω hΩ Γ g b E (fun i => ⟨u i,hu i,he i⟩) 1 zero_lt_one
  have hG' : Summable (fun i => Real.exp (-E i)) := by simpa only [neg_one_mul] using hG
  have := groundLabels_finite E i₀ hG'
  have := actualGroundSpinMeasure_finite E i₀ a (fun i => (fockEntry_l2 Ω hΩ b u none i).1)
  have hpos := actualGroundSpinMeasure_support E i₀ a hmin
  have no₀ := no_elastic_of_integrable_positive_full_lag ν hpos hInt
  have hne : ∀ᵐ w ∂ν, w≠0 := by
    apply ae_iff.mpr
    simpa only [ne_eq,not_not,Set.ofPred_eq_eq_singleton] using no₀
  have hp : ∀ᵐ w ∂ν, 0<w := by
    filter_upwards [hpos,hne] with w h₁ h₂
    exact lt_of_le_of_ne h₁ h₂.symm
  obtain ⟨σ,hσ,hspos,heq⟩ := actual_original_groundMixture_stieltjes Ω hΩ Γ g b E u hu he i₀ hmin
  refine ⟨σ,hσ,fun _ => ⟨hspos,fun s => ?_⟩⟩
  have hSpin : Transfer.mc (Transfer.dm (Passive.line ν)) s = selfBathAxis ν (s^2) := by
    rw [Transfer.mc,Transfer.dm_int (bareLine_measurable_for_finite ν) (Passive.line_nn ν)]
    exact (Transfer.spectral_integral hp hInt).2.2 s
  change Transfer.stieltjes σ s =
    Transfer.mc (Transfer.dm (Passive.line ν)) s/
      (1+Transfer.mc (Transfer.dm K) s*Transfer.mc (Transfer.dm (Passive.line ν)) s)
  rw [hK,hSpin,actual_mix_spin_measure_axis Ω hΩ Γ g b E u hu he i₀ hmin _ (sq_nonneg s)]
  simpa only [Transfer.stieltjes,mul_comm (∑ j, 2*Ω j*(g j)^2/((Ω j)^2+s^2))] using (heq (s^2) (sq_nonneg s)).symm

end SKFock

#print axioms SKFock.actual_mix_spin_measure_axis
#print axioms SKFock.actual_mix_spin_removal
