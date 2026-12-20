module
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import SKClonePressureTailConcentration

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral ProbabilityTheory Finset
open scoped ENNReal NNReal Classical BigOperators
namespace SK

variable {n : ℕ} {R W : Type} [Fintype R] [Fintype W] {Γ β θ : ℝ}

theorem clone_restricted_sample_meas (hΓ : 0≤Γ) (hβ : 0<β) (hn : 0<n)
    (D : R×R→Kern) (ε θ : ℝ) (r : W→R)
    (hE : cloneFreeGroup n R Γ β (cloneExactGroupWindow β D ε)≠0) :
    Measurable (cloneRestrictedSamplePressure (n:=n) Γ β θ D ε r) := by
  have hQ := clone_exact_group_prior_prob hΓ hβ D ε hE
  unfold cloneRestrictedSamplePressure
  exact (measurable_const.add (g_z_m _
    (clone_restricted_test_tame hn β θ D ε r) (clone_restricted_load_tame (n:=n) β D ε) 1 0).log).div_const _

/-- The literal original retained tests are compared on the true
same-disorder Gibbs normalization. A genuine quenched expected
sample log gap is sufficient for an explicit vanishing annealed
tail, without claiming exponential concentration of the logs. -/
theorem clone_original_annealed_constrained_tail (hΓ : 0≤Γ) (hβ : 0<β) (hn : 0<n) (hθ : 0≤θ)
    (r : W→R) (D : R×R→Kern) (ε b η : ℝ) {τ : ℝ} (hτ : 0<τ)
    (hE : cloneFreeGroup n R Γ β (cloneExactGroupWindow β D ε)≠0) :
    let F := cloneRestrictedSamplePressure (n:=n) Γ β θ D ε r
    let f := fun g : Sample n=>samplePressure Γ β 1 0 g 0
    let B := cloneExactGroupWindow β D ε ∩ {p | b<clone_original_actual_empirical_moment β r p}
    (∫ g,F g ∂disorder n)-(Fintype.card R:ℝ)*(∫ g,f g ∂disorder n)-θ*b+
      ((Fintype.card R:ℝ)+1)*τ≤-η →
    (∫ g : Sample n,
      (Measure.pi (fun _ : R=>gibbsLoops (energy g) Γ β)).real B ∂disorder n) ≤
      Real.exp (-(n:ℝ)*η) + ((Fintype.card R:ℝ)^2+1)*β^2/(n:ℝ)/τ^2 := by
  intro F f B hGap
  let A₁ := {g : Sample n | τ≤|F g-∫ x,F x ∂disorder n|}
  let A₀ := {g : Sample n | τ≤|f g-∫ x,f x ∂disorder n|}
  let A := A₁ ∪ A₀
  let c := Real.exp (-(n:ℝ)*η)
  have hm := clone_restricted_sample_meas hΓ hβ hn D ε θ r hE
  have hf : Measurable f := ((volume_meas hΓ hβ n 1 0 0).log).div_const _
  have hA₁ : MeasurableSet A₁ := measurableSet_le measurable_const ((hm.sub measurable_const).abs)
  have hA₀ : MeasurableSet A₀ := measurableSet_le measurable_const ((hf.sub measurable_const).abs)
  have hA : MeasurableSet A := hA₁.union hA₀
  have hB : MeasurableSet B := (clone_exact_group_window_meas β D ε).inter
    (measurableSet_lt measurable_const (clone_empirical_moment_meas β r))
  let p (g : Sample n) := (Measure.pi (fun _ : R=>gibbsLoops (energy g) Γ β)).real B
  have hpM : Measurable p := by
    have h := clone_site_actual_product_measure_meas (R:=R) (n:=n) hΓ hβ 0 0
    unfold p Measure.real
    simp_rw [← clone_marked_zero_exact hΓ hβ] 
    exact ((Measure.measurable_coe hB).comp h).ennreal_toReal
  have hp1 (g : Sample n) : p g≤1 := by
    have hν := gibbs_probability (energy g) hΓ hβ.le
    have hν' : ∀ _ : R,IsProbabilityMeasure (gibbsLoops (energy g) Γ β) := fun _=>hν
    exact measureReal_le_one
  have hpI : Integrable p (disorder n) := (integrable_const (1:ℝ)).mono' hpM.aestronglyMeasurable
    (ae_of_all _ (fun g=>by rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg];exact hp1 g))
  have hGood (g : Sample n) (hg : g∉A) : p g≤c := by
    have h₁ : |F g-∫ x,F x ∂disorder n|<τ := lt_of_not_ge (fun p=>hg (Or.inl p))
    have h₀ : |f g-∫ x,f x ∂disorder n|<τ := lt_of_not_ge (fun p=>hg (Or.inr p))
    have hG : F g-(Fintype.card R:ℝ)* f g-θ*b≤-η := by
      have hL := (abs_lt.mp h₀).1
      have hR := (abs_lt.mp h₁).2
      have hd : 0≤(Fintype.card R:ℝ) := Nat.cast_nonneg _
      nlinarith only [mul_le_mul_of_nonneg_left hL.le hd,hR,hGap]
    have hν := gibbs_probability (energy g) hΓ hβ.le
    have hν' : ∀ _ : R,IsProbabilityMeasure (gibbsLoops (energy g) Γ β) := fun _=>hν
    unfold p c Measure.real
    exact ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.exp_pos _).le).mp
      (clone_exact_restricted_sample_gap hΓ hβ hn hθ r D ε b η g hE hG))
  have hpBound (g : Sample n) : p g≤c+A.indicator (fun _=>(1:ℝ)) g := by
    by_cases h : g∈A
    · rw [indicator_of_mem h]
      exact (hp1 g).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
    · rw [indicator_of_notMem h,add_zero]
      exact hGood g h
  have he : (∫ g,p g ∂disorder n)≤c+(disorder n).real A := by
    have hi : Integrable (fun g : Sample n=>c+A.indicator (fun _=>(1:ℝ)) g) (disorder n) := (integrable_const c).add ((integrable_const (1:ℝ)).indicator hA)
    have he := integral_mono hpI hi hpBound
    rw [integral_add (f:=fun _=>c) (g:=A.indicator (fun _=>(1:ℝ))) (integrable_const _)
      ((integrable_const _).indicator hA),integral_const,probReal_univ,one_smul,
      integral_indicator_const _ hA,smul_eq_mul,mul_one] at he
    exact he
  refine he.trans (add_le_add (show c≤Real.exp (-(n:ℝ)*η) from le_rfl) ?_)
  have hb₁ := clone_restricted_pressure_chebyshev hΓ hβ hn D ε θ r hτ hE
  have hb₀ := clone_squared_markov ((volume_ltwo hΓ hβ n 1 0 0).sub (memLp_const _)) hτ
    (finite_variance hΓ hβ hn 0 0)
  have ha := (measureReal_union_le A₁ A₀).trans (add_le_add hb₁ hb₀)
  exact ha.trans_eq (by ring)

end SK
end
end
#print axioms SK.clone_original_annealed_constrained_tail
