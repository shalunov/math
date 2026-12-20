module
public import SKTubeApprox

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

def exceedProbe (β : ℝ) (K : Kern) (w ε : ℝ) (n : ℕ) :=
  {p : History n | oscProbe β K w + ε < oscProbe β (crossQ β p p) w}

theorem probe_passage (hg : 0 ≤ Γ) (hb : 0 < β)
    (h : ∀ w : ℝ, 0 < w → ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => (annealed n Γ β).real (exceedProbe β K w ε n)) atTop (𝓝 0)) :
    UpperProbes hg hb K := by
  intro ρ hl w hw
  filter_upwards [grid_good hl,supported_grid ρ] with z hz hs
  by_contra! gt
  let δ := (oscProbe β (unitProfile Γ hb z) w - oscProbe β K w)/10
  have hd : 0 < δ := div_pos (sub_pos.mpr gt) (by norm_num)
  have q := ((widthD_limit β).const_mul Γ).const_mul 8
  rw [mul_zero,mul_zero] at q
  obtain ⟨m,hm⟩ := (q.eventually (gt_mem_nhds hd)).exists
  have u : z ∈ tubeGrid hb z m δ := Set.mem_iInter₂.mpr fun i j => by
    simp only [Set.mem_ofPred_eq,sub_self,abs_zero];exact hd
  apply hs _ (tubeGrid_open hb z m δ) u
  apply limit_zero_open hl _ (tubeGrid_open hb z m δ)
  have a := (excessive_small hg hb m hd).add (h w hw δ hd)
  rw [zero_add] at a
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds a
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have := annealed_prob hg hb.le n
  let A := excessive β m n (Γ*widthD β m+δ)
  let B := exceedProbe β K w δ n
  refine le_trans ?_ (measureReal_union_le A B)
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [annealed_valid hg hb n] with p hp
  intro e
  by_cases c : p ∈ A
  · exact Or.inl c
  right
  change oscProbe β K w + δ < oscProbe β (crossQ β p p) w
  have b := (abs_le.mp (tube_probe hg hz w hn p hp e c)).2
  change 8*(Γ*widthD β m) < δ at hm
  unfold δ at *
  linarith

theorem osc_mem (hb : 0 < β) (w : ℝ) : MemLp (oscillator β w) 2 clock2 :=
  MemLp.of_bound ((osc_joint β).comp ((continuous_const (y := w)).prodMk
    continuous_id)).aestronglyMeasurable 1 ((osc_bound hb).mono fun _ a => a w)

def probeMark (hb : 0 < β) (w : ℝ) : Kern := (osc_mem hb w).toLp _

theorem finite_probe (hb : 0 < β) (w : ℝ) (p : History n) :
    inner ℝ (probeMark hb w) (Qblock β p) = oscProbe β (crossQ β p p) w := by
  rw [test_repr]
  exact integral_congr_ae ((osc_mem hb w).coeFn_toLp.mono fun _ h => congrArg (· * _) h)

theorem exceed_meas (hb : 0 < β) (K : Kern) (w ε : ℝ) (n : ℕ) :
    MeasurableSet (exceedProbe β K w ε n) := by
  unfold exceedProbe
  simp_rw [← finite_probe hb]
  exact measurableSet_lt measurable_const (test_meas ..)

-- REPORTS
end SK
end
end
#check SK.probe_passage
#print axioms SK.probe_passage
#check SK.osc_mem
#print axioms SK.osc_mem
#check SK.finite_probe
#print axioms SK.finite_probe
#check SK.exceed_meas
#print axioms SK.exceed_meas
