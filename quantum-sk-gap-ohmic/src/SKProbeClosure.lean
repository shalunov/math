module
public import SKOscillator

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

def UpperProbes (hg : 0 ≤ Γ) (hb : 0 < β) (K : Kern) : Prop :=
  ∀ ρ, GridLimit hg hb ρ → ∀ w : ℝ, 0 < w → ∀ᵐ z ∂(ρ : Measure _),
    oscProbe β (unitProfile Γ hb z) w ≤ oscProbe β K w

theorem all_probes (h : UpperProbes hg hb K) (hl : GridLimit hg hb μ) :
    ∀ᵐ z ∂(μ : Measure _), ∀ w, oscProbe β (unitProfile Γ hb z) w ≤ oscProbe β K w := by
  let v := fun (q : ℚ) (j : ℕ) => |(q:ℝ)| + 1/((j:ℝ)+1)
  have a (q : ℚ) (j : ℕ) := h _ hl (v q j) (by unfold v;positivity)
  filter_upwards [grid_good hl,ae_all_iff.mpr fun q => ae_all_iff.mpr (a q)] with z hz e
  have m := osc_cont hb ((profile_mem hg hz).integrable (by norm_num))
  have d := osc_cont hb ((Lp.memLp K).integrable (by norm_num))
  intro w
  refine Rat.denseRange_cast.induction_on w (isClosed_le m d) (fun q => ?_)
  have l : Tendsto (v q) atTop (𝓝 |(q:ℝ)|) := by
    simpa only [v,add_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add |(q:ℝ)|
  have r := le_of_tendsto_of_tendsto' ((m.tendsto _).comp l) ((d.tendsto _).comp l) (e q)
  simpa only [oscProbe,oscillator,abs_abs] using r

theorem probe_dominates (hg : 0 ≤ Γ) (hz : GridGood Γ hb z)
    (h : FoldedLaw β (profile Γ hb z) (ν : Measure ℝ))
    (e : ∀ w, oscProbe β (unitProfile Γ hb z) w ≤ oscProbe β K w) :
    unitMoment Γ hb z ≤ inner ℝ ((profile_mem hg hz).toLp _) K := by
  have a := (profile_mem hg hz).integrable (by norm_num)
  have b := (Lp.memLp K).integrable (by norm_num)
  have d := integral_mono (osc_int hb ν a) (osc_int hb ν b) e
  rw [osc_exchange hb h (unit_cont hg hb z).measurable a,
    osc_exchange hb h (Lp.stronglyMeasurable K).measurable b] at d
  rw [unitMoment,L2.inner_def]
  simp only [sq]
  refine d.trans_eq (integral_congr_ae ?_)
  filter_upwards [(profile_mem hg hz).coeFn_toLp] with y hy
  rw [Real.inner_apply,hy,mul_comm]

theorem moment_repr (hg : 0 ≤ Γ) (hz : GridGood Γ hb z) :
    unitMoment Γ hb z = ‖(profile_mem hg hz).toLp _‖^2 := by
  rw [unitMoment,← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(profile_mem hg hz).coeFn_toLp] with y hy
  rw [Real.inner_apply,hy,sq]

theorem probe_distance (h : UpperProbes hg hb K) (hl : GridLimit hg hb μ) :
    ∀ᵐ z ∂(μ : Measure _), ∀ hz : GridGood Γ hb z,
      ‖(profile_mem hg hz).toLp _ - K‖^2 ≤ ‖K‖^2 - unitMoment Γ hb z := by
  obtain ⟨f,_,s⟩ := measurable_random_law hl
  filter_upwards [s,all_probes h hl] with z hz a
  intro hgood
  have b := probe_dominates hg hgood hz a
  rw [norm_sub_sq_real,← moment_repr hg hgood]
  linarith

theorem unmarked_identification (h : UpperProbes hg hb K)
    (m : Tendsto (diagonalMoment Γ β) atTop (𝓝 (‖K‖^2))) : PhysicalCenter hg hb K := by
  intro ρ hl
  obtain ⟨N,hN,l⟩ := hl.subsequence
  have eq : (∫ z, unitMoment Γ hb z ∂(ρ : Measure _)) = ‖K‖^2 :=
    tendsto_nhds_unique (norm_passage hN l) (m.comp hN)
  have a := probe_distance h hl
  have b : (0 : GridSpace β → ℝ) ≤ᵐ[(ρ : Measure _)] fun z => ‖K‖^2-unitMoment Γ hb z := by
    filter_upwards [a,grid_good hl] with z hz hg'
    exact (sq_nonneg _).trans (hz hg')
  have w := (integral_eq_zero_iff_of_nonneg_ae b ((integrable_const _).sub (unit_integrable hl))).mp
    (by rw [integral_sub (integrable_const _) (unit_integrable hl),eq];simp)
  filter_upwards [a,w,grid_good hl] with z hz hw good
  have d := le_antisymm ((hz good).trans_eq hw) (sq_nonneg _)
  have j := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp d))
  exact (profile_mem hg good).coeFn_toLp.symm.trans (Lp.ext_iff.mp j)

-- REPORTS
end SK
end
end
#check SK.all_probes
#print axioms SK.all_probes
#check SK.probe_dominates
#print axioms SK.probe_dominates
#check SK.moment_repr
#print axioms SK.moment_repr
#check SK.probe_distance
#print axioms SK.probe_distance
#check SK.unmarked_identification
#print axioms SK.unmarked_identification
