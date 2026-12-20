module

public import SKFockMixtureRemovalClient
public import SKFockCutoffProfileOrder

@[expose] public section

namespace SKFock

open Filter MeasureTheory Set
open scoped Topology

variable {μ : Measure ℝ} {Γ : ℝ} {n : ℕ}

noncomputable def CutoffGround.gibbsMixLaw (b : CutoffGround μ Γ n) : Measure ℝ :=
  actualGroundSpinMeasure b.energy b.i₀
    (fockEntry (cutoffGrid n) (cutoffGrid_pos n) b.basis b.vec none)

noncomputable def CutoffGround.gibbsMixLag (b : CutoffGround μ Γ n) : ℝ → ℝ :=
  Passive.line b.gibbsMixLaw

theorem CutoffGround.gibbsMixLaw_finite (b : CutoffGround μ Γ n) : IsFiniteMeasure b.gibbsMixLaw := by
  have h := original_gibbs_summable (cutoffGrid n) (cutoffGrid_pos n) Γ
    (oscillatorCoupling μ n) b.basis b.energy (fun i => ⟨b.vec i,b.vec_exact i,b.eigen i⟩)
    1 zero_lt_one
  have hs : Summable (fun i => Real.exp (-b.energy i)) := by simpa only [neg_one_mul] using h
  have := groundLabels_finite b.energy b.i₀ hs
  exact actualGroundSpinMeasure_finite b.energy b.i₀ _
    (fun i => (fockEntry_l2 (cutoffGrid n) (cutoffGrid_pos n) b.basis b.vec none i).1)

theorem CutoffGround.gibbsMixLag_measurable (b : CutoffGround μ Γ n) : Measurable b.gibbsMixLag := by
  have := b.gibbsMixLaw_finite
  exact bareLine_measurable_for_finite b.gibbsMixLaw

theorem CutoffGround.gibbsMixLaw_nonnegative_support (b : CutoffGround μ Γ n) :
    ∀ᵐ w ∂b.gibbsMixLaw, 0≤w := by
  have : Countable b.I := occupation_hilbert_basis_countable b.basis
  exact actualGroundSpinMeasure_support b.energy b.i₀ _ b.minimizing

noncomputable def CutoffGround.gibbsSpinLag (b : CutoffGround μ Γ n) (β t : ℝ) : ℝ :=
  trueGibbsLag b.energy
    (fun i j => (fockEntry (cutoffGrid n) (cutoffGrid_pos n) b.basis b.vec none i j)^2)
    β |t|

theorem CutoffGround.gibbsSpinLag_tendsto (b : CutoffGround μ Γ n) (t : ℝ) :
    Tendsto (fun β => b.gibbsSpinLag β t) atTop (𝓝 (b.gibbsMixLag t)) :=
  original_fock_gibbs_cold_spin_law (cutoffGrid n) (cutoffGrid_pos n) Γ
    (oscillatorCoupling μ n) b.basis b.energy b.vec b.vec_exact b.eigen b.i₀ b.minimizing (abs_nonneg t)

theorem bareTime_measurable (μ : Measure ℝ) (n : ℕ) : Measurable (bareTime μ n) := by
  unfold bareTime Transfer.free
  fun_prop

/-- Exact finite oscillator cutoff client: known physical thermal Feynman–
Kac serves both the cutoff ring and the untouched Gibbs operator trace.
No lower cold limit, ground simplicity, elastic assumption, or fictitious
one-spin model is inserted. The actual upper canonical cold limit and
one common upper susceptibility cap remain explicit physical inputs. -/
theorem original_gibbs_mix_cutoff_from_true_thermal_trace
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hpos : ∀ᵐ w ∂μ, 0<w) (hχ : Integrable (fun w => 2/w) μ)
    {Γ : ℝ} (hg : 0<Γ) (b : ∀ n, CutoffGround μ Γ n)
    (J : ℝ → SK.Kern) (L : ℝ → ℕ → SK.Kern)
    (gHigh : ℝ → ℝ → ℝ) (gLow : ℝ → ℕ → ℝ → ℝ)
    (FKHigh : ∀ β, 0<β → SK.ActualTerminal.PhysicalCutoffRing Γ β (J β)
      (thermalSpectralBare μ β) (gHigh β))
    (FKLow : ∀ β, 0<β → ∀ n, SK.ActualTerminal.PhysicalCutoffRing Γ β (L β n)
      (thermalCutoffBare μ β n) (gLow β n))
    (traceMatch : ∀ β, 0<β → ∀ n t, |t|≤β/2 → gLow β n t = (b n).gibbsSpinLag β t)
    (M : ℝ) (hM : 0≤M) (χHigh : ∀ β, 0<β → (∫ t in 0..β, gHigh β t)≤M)
    (aβ : ℕ → ℝ) (hb : ∀ j, 0<aβ j) (hInf : Tendsto aβ atTop atTop)
    (highCold : ∀ᵐ t ∂(volume : Measure ℝ),
      Tendsto (fun j => gHigh (aβ j) t) atTop (𝓝 (Passive.line μ t))) :
    Tendsto (fun n => ∫ t, |(b n).gibbsMixLag t-Passive.line μ t|) atTop (𝓝 0) ∧
      ∀ n, (b n).gibbsMixLaw {0}=0 ∧ Integrable (b n).gibbsMixLag ∧
        ∃ σ : Measure ℝ, IsFiniteMeasure σ ∧
          Transfer.Removal (fun _ : Unit => (b n).gibbsMixLag) (bareTime μ n) (fun _ => σ) := by
  have hOrd (β : ℝ) (hβ : 0<β) (n : ℕ) :=
    SK.ActualTerminal.cutoff_ring_susceptibility_order hg hβ
      (FKHigh β hβ) (FKLow β hβ n) (fun t => (thermalCutoffBare_order μ hpos hχ hβ n t).2)
  obtain ⟨e,he,hE⟩ := original_thermal_cutoff_ring_stability μ hpos hχ hg J L gHigh gLow FKHigh FKLow M hM
    (fun β hβ => ⟨(hOrd β hβ 0).1.trans (hOrd β hβ 0).2,χHigh β hβ⟩)
    (fun β hβ n => ⟨(hOrd β hβ n).1,(hOrd β hβ n).2.trans (χHigh β hβ)⟩)
  have hlo (n : ℕ) (t : ℝ) : Tendsto (fun j => gLow (aβ j) n t) atTop (𝓝 ((b n).gibbsMixLag t)) := by
    refine ((b n).gibbsSpinLag_tendsto t |>.comp hInf).congr' ?_
    filter_upwards [hInf.eventually (eventually_ge_atTop (2*|t|))] with j hj
    exact (traceMatch (aβ j) (hb j) n t (by linarith)).symm
  have hdiff (n : ℕ) : Integrable (fun t => |(b n).gibbsMixLag t-Passive.line μ t|) ∧
      (∫ t, |(b n).gibbsMixLag t-Passive.line μ t|)≤M^2*e n := by
    have hpin (j : ℕ) : (∫ t in 0..aβ j, |gLow (aβ j) n t-gHigh (aβ j) t|) ≤ M^2*e n := by
      simpa only [abs_sub_comm] using hE (aβ j) (hb j) n
    have hE0 : 0≤M^2*e n :=
      (intervalIntegral.integral_nonneg (hb 0).le (fun _ _ => abs_nonneg _)).trans (hpin 0)
    exact cold_cutoff_L1_of_ring hb hInf
      (fun j => (FKLow (aβ j) (hb j) n).correl_meas)
      (fun j => (FKHigh (aβ j) (hb j)).correl_meas)
      (fun j => (FKLow (aβ j) (hb j) n).correl_periodic)
      (fun j => (FKHigh (aβ j) (hb j)).correl_periodic)
      (fun j => (FKLow (aβ j) (hb j) n).correl_bound)
      (fun j => (FKHigh (aβ j) (hb j)).correl_bound)
      (b n).gibbsMixLag_measurable (bareLine_measurable_for_finite μ) (Eventually.of_forall (hlo n))
      highCold hE0 hpin
  constructor
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ : ℕ => (0:ℝ))
      (h := fun n => M^2*e n) tendsto_const_nhds
    · simpa only [mul_zero] using (tendsto_const_nhds (x := M^2)).mul he
    · exact fun _ => integral_nonneg fun _ => abs_nonneg _
    · exact fun n => (hdiff n).2
  · intro n
    have := (b n).gibbsMixLaw_finite
    have hiHigh := bareLine_integrable μ hpos hχ
    have hD : Integrable (fun t => (b n).gibbsMixLag t-Passive.line μ t) := by
      apply (integrable_norm_iff ((b n).gibbsMixLag_measurable.sub
        (bareLine_measurable_for_finite μ)).aestronglyMeasurable).mp
      change Integrable (fun t => ‖(b n).gibbsMixLag t-Passive.line μ t‖)
      simpa only [Real.norm_eq_abs] using (hdiff n).1
    have hi : Integrable (b n).gibbsMixLag := by
      have h := hD.add hiHigh
      refine h.congr (Eventually.of_forall fun t => ?_)
      exact sub_add_cancel ((b n).gibbsMixLag t) (Passive.line μ t)
    refine ⟨no_elastic_of_integrable_positive_full_lag _ (b n).gibbsMixLaw_nonnegative_support hi,hi,?_⟩
    apply actual_mix_spin_removal (cutoffGrid n) (cutoffGrid_pos n) Γ (oscillatorCoupling μ n)
      (b n).basis (b n).energy (b n).vec (b n).vec_exact (b n).eigen (b n).i₀
      (b n).minimizing (bareTime μ n) _ hi
    intro s
    rw [Transfer.mc,Transfer.dm_int (bareTime_measurable μ n) (bareTime_nonneg μ n)]
    exact bareTime_cosine μ n s

end SKFock

#print axioms SKFock.original_gibbs_mix_cutoff_from_true_thermal_trace
