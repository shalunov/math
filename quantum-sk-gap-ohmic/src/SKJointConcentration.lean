module
public import SKSubsequence

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {β Γ t : ℝ} {ν : ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure CompactX}
variable {c : ℝ → ℝ} {D : Set ℝ}
variable {n : ℕ} {hg : 0 ≤ Γ} {hb : 0 < β} {μ : ProbabilityMeasure (GridSpace β)}
variable {N : ℕ → ℕ}

def pathError (Γ β t a : ℝ) (g : Sample n) :=
  ∫ p, |Q p 0 t-a| ∂gibbsLoops (energy g) Γ β

def jointError (Γ β t a : ℝ) (n : ℕ) := ∫ g, pathError Γ β t a g ∂disorder n

theorem pathError_int (hg : 0 ≤ Γ) (hb : 0 < β) (t a : ℝ) (n : ℕ) :
    Integrable (pathError Γ β t a) (disorder n) := by
  have hM : Measurable (fun p : History n => |Q p 0 t-a|) :=
    (continuous_abs : Continuous (abs : ℝ → ℝ)).measurable.comp
      ((Q_meas n 0 t).sub measurable_const)
  have m : Measurable (pathError (n := n) Γ β t a) := by
    have e (g : Sample n) : pathError Γ β t a g =
        (∫⁻ p, ENNReal.ofReal |Q p 0 t-a| ∂gibbsLoops (energy g) Γ β).toReal :=
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => abs_nonneg _)
        hM.aestronglyMeasurable
    simp_rw [funext e]
    exact ((Measure.measurable_lintegral hM.ennreal_ofReal).comp
      ((joint_law hg hb.le).comp energy_meas)).ennreal_toReal
  apply Integrable.of_bound m.aestronglyMeasurable (1+|a|)
  filter_upwards with g
  have := gibbs_probability (energy g) hg hb.le
  have b (p : History n) : ‖|Q p 0 t-a|‖ ≤ 1+|a| := by
    rw [Real.norm_eq_abs,abs_abs]
    exact (abs_sub ..).trans (add_le_add_left (Q_cap ..) _)
  simpa only [probReal_univ,mul_one,pathError] using
    norm_integral_le_of_norm_le_const (μ := gibbsLoops (energy g) Γ β) (Eventually.of_forall b)

theorem lag_markov (hn : 0 < n) (hg : 0 ≤ Γ) (hb : 0 < β) (ht : t ∈ Icc 0 β)
    (a : ℝ) {ε : ℝ} (he : 0 < ε) :
    (disorder n).real {g | ε < |thermalLag β (orderedSpectrum hn Γ β g) t-a|} ≤
      jointError Γ β t a n / ε := by
  have l (g : Sample n) :
      |thermalLag β (orderedSpectrum hn Γ β g) t-a| ≤ pathError Γ β t a g := by
    have := gibbs_probability (energy g) hg hb.le
    have i : Integrable (fun p : History n => Q p 0 t) (gibbsLoops (energy g) Γ β) :=
      Integrable.of_bound (Q_meas ..).aestronglyMeasurable 1
        (Eventually.of_forall fun p => by rw [Real.norm_eq_abs];exact Q_cap ..)
    have b := abs_integral_le_integral_abs (μ := gibbsLoops (energy g) Γ β)
      (f := fun p => Q p 0 t-a)
    rw [integral_sub i (integrable_const _),integral_const,probReal_univ,one_smul] at b
    rw [orderedSpectrum,actual_path_lag hn _ hg ht]
    exact b
  have w := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ =>
    integral_nonneg fun _ => abs_nonneg _) (pathError_int hg hb t a n) ε
  apply le_trans _ ((le_div_iff₀' he).mpr w)
  exact measureReal_mono fun g h => (le_of_lt h).trans (l g)

theorem joint_to_sample (hg : 0 ≤ Γ) (hb : 0 < β) (ht : t ∈ Icc 0 β)
    (pos : ∀ k, 0 < N k) {a : ℝ}
    (e : Tendsto (fun k => jointError Γ β t a (N k)) atTop (𝓝 0)) :
    NearReal (fun k => disorder (N k)) (fun k g =>
      thermalLag β (orderedSpectrum (pos k) Γ β g) t) a := by
  intro ε he
  let E := fun k => {g | ε < |thermalLag β (orderedSpectrum (pos k) Γ β g) t-a|}
  have h : Tendsto (fun k => (disorder (N k)).real (E k)) atTop (𝓝 0) := by
    have r := e.div_const ε
    rw [zero_div] at r
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds r
      (fun _ => measureReal_nonneg) fun k => lag_markov (pos k) hg hb ht a he
  have p := ENNReal.tendsto_ofReal h
  rw [ENNReal.ofReal_zero] at p
  exact p.congr fun k => ENNReal.ofReal_toReal (measure_ne_top _ _)

-- REPORTS
end SK
end
end
#check SK.pathError_int
#print axioms SK.pathError_int
#check SK.lag_markov
#print axioms SK.lag_markov
#check SK.joint_to_sample
#print axioms SK.joint_to_sample
