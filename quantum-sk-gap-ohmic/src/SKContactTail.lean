module
public import SKOscillatorContact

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

variable {F : Kern → ℝ}

variable {r δ : ℝ}

theorem local_cost (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n) (D : Kern) (g : Sample n)
    (b : β^2/4 * (9*r)^2 ≤ δ)
    (d : contactValue β (samplePressure Γ β 1 (-(β^2/4)) g) 0 D + 2*δ ≤
      samplePressure Γ β 1 0 g 0) :
    (gibbsLoops (energy g) Γ β).real (onNet β r {D} n) ≤ Real.exp (-(n*δ)) := by
  have c := continuum_cover hg hb 1 0 (by positivity : 0 ≤ β^2/4) 0 g
    (fun _ : Unit => D) (δ := (9*r)^2) (net_meas β r {D} n)
    (fun p e => by
      obtain ⟨Y,hY,u⟩ := e
      rw [Finset.mem_singleton.mp hY] at u
      exact ⟨(),u⟩)
  rw [base_cut hg hb g (net_meas β r {D} n), Fintype.sum_unique,touched_exp hg hb hn] at c
  rw [← mul_le_mul_iff_right₀ (volume_pos hg hb 1 0 0 g)]
  refine c.trans ?_
  have a : volumeZ Γ β 1 0 0 g = Real.exp (n*samplePressure Γ β 1 0 g 0) := by
    rw [samplePressure,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0),Real.exp_log (volume_pos hg hb ..)]
  rw [a,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left b (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_left d (Nat.cast_nonneg n)]

def correctionEvent (Γ β : ℝ) (D : Kern) (δ : ℝ) (n : ℕ) :=
  {g : Sample n | δ^2 ≤ centeredMark Γ β (-(β^2/4)) D g ^ 2}

theorem correction_meas (hg : 0 ≤ Γ) (hb : 0 < β) (D : Kern) (δ : ℝ) (n : ℕ) :
    MeasurableSet (correctionEvent Γ β D δ n) := by
  have a : Measurable (centeredMark (n := n) Γ β (-(β^2/4)) D) :=
    ((volume_meas hg hb n 1 (-(β^2/4)) D).log.div_const _).sub measurable_const
  exact measurableSet_le measurable_const (a.pow_const 2)

theorem cost_decay (hg : 0 ≤ Γ) (hb : 0 < β) (hn' : Tendsto N atTop atTop)
    (D : Kern) (hd : 0 < δ) (b : β^2/4 * (9*r)^2 ≤ δ)
    (gap : ∀ᶠ j in atTop, 4*δ < physicalPressure (N j) Γ β 0 -
      contactValue β (correctedPressure (N j) Γ β 1) 0 D) :
    Tendsto (fun j => (annealed (N j) Γ β).real (onNet β r {D} (N j))) atTop (𝓝 0) := by
  let Y := shiftedMark (β^2/4) 0 D
  have a : Tendsto (fun n : ℕ => β^2 / (n:ℝ) / δ^2) atTop (𝓝 0) := by
    simpa only [zero_div] using (tendsto_const_nhds (x := β^2) |>.div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))).div_const (δ^2)
  have l := ((self_averaging hg hb 0 hd).add a).add (volume_exp_zero hd 1)
  simp only [one_mul,zero_add] at l
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (l.comp hn')
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hn'.eventually (eventually_gt_atTop 0),gap] with j hn e
  let n := N j
  simp only [Function.comp_apply]
  change 0 < n at hn
  have i : MemLp (centeredMark Γ β (-(β^2/4)) Y) 2 (disorder n) :=
    (volume_ltwo hg hb n 1 _ Y).sub (memLp_const _)
  have p : (disorder n).real (correctionEvent Γ β Y δ n) ≤ β^2 / n / δ^2 := by
    rw [le_div_iff₀' (by positivity : 0 < δ^2)]
    exact (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
      ((memLp_two_iff_integrable_sq i.aestronglyMeasurable).mp i) _).trans (finite_variance hg hb hn _ _)
  refine le_trans ?_ (add_le_add ((measureReal_union_le (fluctEvent Γ β 0 δ n)
    (correctionEvent Γ β Y δ n)).trans (add_le_add le_rfl p)) le_rfl)
  apply split_sample hg hb (net_meas β r {D} n)
    ((fluct_meas hg hb 0 δ n).union (correction_meas hg hb Y δ n)) (Real.exp_pos _).le
  intro g v
  have f := (abs_lt.mp (lt_of_not_ge (show ¬ δ ≤ |fluct Γ β 0 g| from fun x => v (Or.inl x)))).1
  have q : centeredMark Γ β (-(β^2/4)) Y g ^ 2 < δ^2 := lt_of_not_ge fun x => v (Or.inr x)
  have t : centeredMark Γ β (-(β^2/4)) Y g < δ := by nlinarith
  apply local_cost hg hb hn D g b
  change 4*δ < physicalPressure n Γ β 0-contactValue β (correctedPressure n Γ β 1) 0 D at e
  unfold contactValue correctedPressure at e
  simp only [one_pow,one_mul] at e
  unfold centeredMark Y at t
  unfold fluct at f
  unfold contactValue
  linarith

-- REPORTS
end SK
end
end
#check SK.local_cost
#print axioms SK.local_cost
#check SK.correction_meas
#print axioms SK.correction_meas
#check SK.cost_decay
#print axioms SK.cost_decay
