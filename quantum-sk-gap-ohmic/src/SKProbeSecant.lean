module
public import SKProbeMarkov

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {β Γ t : ℝ} {ν : ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure CompactX}
variable {c : ℝ → ℝ} {D : Set ℝ}
variable {n : ℕ} {hg : 0 ≤ Γ} {hb : 0 < β} {μ : ProbabilityMeasure (GridSpace β)}
variable {N : ℕ → ℕ}
variable {z : GridSpace β} {f : ℝ × ℝ → ℝ} {K : Kern}

theorem split_sample (hg : 0 ≤ Γ) (hb : 0 < β) {A : Set (History n)}
    {B : Set (Sample n)} (ha : MeasurableSet A) (hB : MeasurableSet B)
    {u : ℝ} (hu : 0 ≤ u)
    (h : ∀ g ∉ B, (gibbsLoops (energy g) Γ β).real A ≤ u) :
    (annealed n Γ β).real A ≤ (disorder n).real B + u := by
  rw [annealed_event hg hb.le ha]
  have hp (g : Sample n) : (gibbsLoops (energy g) Γ β).real A ≤ 1 := by
    have := gibbs_probability (energy g) hg hb.le
    exact (measureReal_mono (subset_univ A) (measure_ne_top _ _)).trans_eq probReal_univ
  have q : Measurable (fun g : Sample n => (gibbsLoops (energy g) Γ β).real A) :=
    ((Measure.measurable_coe ha).comp ((joint_law hg hb.le).comp energy_meas)).ennreal_toReal
  have i : Integrable (fun g : Sample n => (gibbsLoops (energy g) Γ β).real A) (disorder n) :=
    (integrable_const (1:ℝ)).mono' q.aestronglyMeasurable
      (Eventually.of_forall fun g => by rw [Real.norm_of_nonneg measureReal_nonneg];exact hp _)
  have j := (integrable_const (μ := disorder n) (1:ℝ)).indicator hB
  refine (integral_mono i (j.add (integrable_const u)) ?_).trans_eq ?_
  · intro g
    by_cases a : g ∈ B
    · simp only [Pi.add_apply,Set.indicator_of_mem a]
      exact (hp g).trans (le_add_of_nonneg_right hu)
    simp only [Pi.add_apply,Set.indicator_of_notMem a,zero_add]
    exact h g a
  simp only [Pi.add_apply]
  erw [integral_add j (integrable_const u),integral_indicator_one hB,integral_const,
    probReal_univ,one_smul]

def SecantUpper (Γ : ℝ) (hb : 0 < β) (K : Kern) :=
  ∀ w : ℝ, 0 < w → ∀ δ : ℝ, 0 < δ → ∃ u : ℝ, 0 < u ∧ ∀ᶠ n in atTop,
    physicalPressure n Γ β (u • probeMark hb w) - physicalPressure n Γ β 0 ≤
      u * (oscProbe β K w + δ)

theorem probe_suppression (hg : 0 ≤ Γ) (h : SecantUpper Γ hb K)
    (w : ℝ) (hw : 0 < w) (ε : ℝ) (he : 0 < ε) :
    Tendsto (fun n => (annealed n Γ β).real (exceedProbe β K w ε n)) atTop (𝓝 0) := by
  obtain ⟨u,hu,hs⟩ := h w hw (ε/4) (by positivity)
  let M := u • probeMark hb w
  let δ := u*ε/8
  have hd : 0 < δ := by unfold δ;positivity
  have a := ((self_averaging hg hb M hd).add (self_averaging hg hb 0 hd)).add
    (volume_exp_zero (by positivity : 0 < u*ε/2) 1)
  simp only [zero_add,one_mul] at a
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds a
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hs,eventually_gt_atTop 0] with n b hn
  refine le_trans ?_ (add_le_add (measureReal_union_le (fluctEvent Γ β M δ n) (fluctEvent Γ β 0 δ n)) le_rfl)
  apply split_sample hg hb (exceed_meas hb K w ε n)
    ((fluct_meas hg hb M δ n).union (fluct_meas hg hb 0 δ n)) (Real.exp_pos _).le
  intro g e
  apply sample_probe hg hb hn K w ε hu g
  have i := abs_lt.mp (lt_of_not_ge (show ¬ δ ≤ |fluct Γ β M g| from fun p => e (Or.inl p)))
  have j := abs_lt.mp (lt_of_not_ge (show ¬ δ ≤ |fluct Γ β 0 g| from fun p => e (Or.inr p)))
  unfold fluct M δ at i
  unfold fluct δ at j
  linarith [i.2,j.1]

theorem pressure_selects (hg : 0 ≤ Γ) (h : SecantUpper Γ hb K)
    (m : Tendsto (diagonalMoment Γ β) atTop (𝓝 (‖K‖^2))) : PhysicalCenter hg hb K :=
  unmarked_identification (probe_passage hg hb (probe_suppression hg h)) m

-- REPORTS
end SK
end
end
#check SK.split_sample
#print axioms SK.split_sample
#check SK.probe_suppression
#print axioms SK.probe_suppression
#check SK.pressure_selects
#print axioms SK.pressure_selects
