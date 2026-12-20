module

public import SKFockGroundMixtureLaw
public import SKFockColdCutoffStability

@[expose] public section

namespace SKFock

open Filter MeasureTheory Set
open scoped Topology ENNReal

theorem bareLine_measurable_for_finite (ν : Measure ℝ) [IsFiniteMeasure ν] :
    Measurable (Passive.line ν) := by
  have hm : Measurable (fun p : ℝ×ℝ => Real.exp (-p.2*|p.1|)) := by fun_prop
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

/-- Ground elastic survival would obstruct any finite full susceptibility:
a nonzero spectral atom at zero gives a positive lag floor at every t. -/
theorem no_elastic_of_integrable_positive_full_lag (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hpos : ∀ᵐ w ∂ν, 0≤w) (hi : Integrable (Passive.line ν)) :
    ν {0}=0 := by
  let d := ν.real {0}
  have hd : 0≤d := measureReal_nonneg
  have hlow (t : ℝ) : d≤Passive.line ν t := by
    change ν.real {0}≤Passive.line ν t
    rw [← integral_indicator_one (μ := ν) (measurableSet_singleton (0:ℝ))]
    unfold Passive.line
    have hI : Integrable (fun w : ℝ => Real.exp (-w*|t|)) ν := by
      refine (integrable_const (1:ℝ)).mono' (by fun_prop) ?_
      filter_upwards [hpos] with w hw
      rw [Real.norm_of_nonneg (Real.exp_nonneg _),Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hw) (abs_nonneg _)
    apply integral_mono ((integrable_const (1:ℝ)).indicator (measurableSet_singleton _)) hI
    intro w
    by_cases h : w=0
    · subst w
      simp
    · rw [indicator_of_notMem (fun hw => h (mem_singleton_iff.mp hw))]
      exact Real.exp_nonneg _
  have hD : Integrable (fun _ : ℝ => d) := by
    refine hi.mono' aestronglyMeasurable_const ?_
    exact Eventually.of_forall fun t => by
      rw [Real.norm_of_nonneg hd]
      exact hlow t
  have d0 : d=0 := by
    rcases integrable_const_iff.mp hD with he|hfin
    · exact he
    · have := hfin
      have he : (volume : Measure ℝ) univ < ∞ := measure_lt_top _ _
      rw [Real.volume_univ] at he
      exact (lt_irrefl _ he).elim
  exact ((ENNReal.toReal_eq_zero_iff _).mp d0).resolve_right (measure_ne_top _ _)

/-- True finite cutoff Euler-time Gibbs expectations with a uniformly
bounded full-circle susceptibility have no elastic ground spin atom.
The only identification supplied is the actual normalized finite
thermal spin trace, *not* a hypothesized pure ground state. -/
theorem original_fock_gibbs_cold_elastic_zero {I L : Type*} [Fintype L] [DecidableEq L]
    (Ω : L → ℝ) (hΩ : ∀ j, 0<Ω j)
    (Γ : ℝ) (g : L → ℝ) (b : HilbertBasis I ℝ (Fock L)) (E : I → ℝ)
    (u : I → bathDomain Ω) (hu : ∀ i, (u i : Fock L)=b i)
    (he : ∀ i, coupled Ω hΩ Γ g (u i)=E i • b i) (i₀ : I) (hmin : ∀ j, E i₀≤E j)
    (β : ℕ → ℝ) (hp : ∀ j, 0<β j) (hInf : Tendsto β atTop atTop)
    (C : ℕ → ℝ → ℝ) (hm : ∀ j, Measurable (C j))
    (hper : ∀ j, Function.Periodic (C j) (β j))
    (hn : ∀ j t, 0≤C j t) (hc : ∀ j t, |C j t|≤1)
    (M : ℝ) (hM : 0≤M) (hcap : ∀ j, (∫ t in 0..β j, C j t)≤M)
    (hFK : ∀ j t, |t|≤β j → C j t=
      trueGibbsLag E (fun i k => (fockEntry Ω hΩ b u none i k)^2) (β j) |t|) :
    let ν := actualGroundSpinMeasure E i₀ (fockEntry Ω hΩ b u none)
    ν {0}=0 ∧ Integrable (Passive.line ν) := by
  dsimp only
  let a := fockEntry Ω hΩ b u none
  let ν := actualGroundSpinMeasure E i₀ a
  have : Countable I := occupation_hilbert_basis_countable b
  have hG := original_gibbs_summable Ω hΩ Γ g b E (fun i => ⟨u i,hu i,he i⟩) 1 zero_lt_one
  have hG' : Summable (fun i => Real.exp (-E i)) := by simpa only [neg_one_mul] using hG
  have := groundLabels_finite E i₀ hG'
  have := actualGroundSpinMeasure_finite E i₀ a (fun i => (fockEntry_l2 Ω hΩ b u none i).1)
  have hpos := actualGroundSpinMeasure_support E i₀ a hmin
  have hCL (t : ℝ) : Tendsto (fun j => C j t) atTop (𝓝 (Passive.line ν t)) := by
    have hh := (original_fock_gibbs_cold_spin_law Ω hΩ Γ g b E u hu he i₀ hmin (abs_nonneg t)).comp hInf
    refine hh.congr' ?_
    filter_upwards [hInf.eventually (eventually_ge_atTop |t|)] with j hj
    exact (hFK j t hj).symm
  have hL := cold_cutoff_L1_of_ring (C := C) (D := fun _ _ => (0 : ℝ))
    (c := Passive.line ν) (d := fun _ => (0 : ℝ))
    hp hInf hm (fun _ => measurable_const)
    hper (fun _ _ => rfl) hc (fun _ _ => by norm_num)
    (bareLine_measurable_for_finite ν) measurable_const
    (Eventually.of_forall hCL) (Eventually.of_forall fun _ => tendsto_const_nhds) hM
    (fun j => by
      have e (t : ℝ) : |C j t-(0:ℝ)|=C j t := by
        rw [sub_zero,abs_of_nonneg (hn j t)]
      simp_rw [e]
      exact hcap j)
  have hi : Integrable (Passive.line ν) := by
    apply hL.1.congr
    exact Eventually.of_forall fun t => by
      change |Passive.line ν t-(0:ℝ)|=Passive.line ν t
      rw [sub_zero,abs_of_nonneg (Passive.line_nn ν t)]
  exact ⟨no_elastic_of_integrable_positive_full_lag ν hpos hi,hi⟩

end SKFock

#print axioms SKFock.original_fock_gibbs_cold_elastic_zero
