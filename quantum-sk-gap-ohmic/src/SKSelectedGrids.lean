module
public import SKAnnealedGap

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

variable {A E : Set ReplicaTape} {i j e : ℕ} {B : Set ↥Band}
variable {x y : ReplicaTape} {q : ℝ}

variable {U V : Finset ℕ} {c d : ℝ}

variable {W : CovPanel m → ℝ} {μ : Measure (History n)} [IsProbabilityMeasure μ]
variable {ν : Measure (History 1)} [IsProbabilityMeasure ν] {ε t : ℝ}

def modelGain (Γ β γ : ℝ) (X : Kern) (N : ℕ → ℕ) (v : ℕ → ℕ → ℝ) (i : ℕ) :=
  tensorGain (N i) Γ β γ X (v i)

def scalarGrid (Γ : ℝ) (hb : 0 < β) (D X : Kern) (W : CovPanel m → ℝ) (ν : Measure (Edges m)) :=
  ringFree Γ β X + ∫ u, scalarSample hb D (ringLaw Γ β X) W u ∂ν

theorem frame_tolerance (β : ℝ) (D : Kern) {δ : ℝ} (h : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ 2*(frameCost β D*ε) < δ := by
  let f := fun ε => 2*(frameCost β D*ε)
  have g : Continuous f := by unfold f;fun_prop
  exact (eventually_mem_nhdsWithin.and
    (g.continuousWithinAt (s:=Set.Ioi (0:ℝ)) |>.eventually (gt_mem_nhds
      (show f 0 < δ by simpa [f] using h)))).exists

theorem gap_eventually [NeZero m] (hg : 0 ≤ Γ) (hb : 0 < β) (h : γ < 1/2)
    (d : D ∈ optimizerSet β (physicalF Γ β) 0) (w : WickExtension m W)
    (a : 0 < t) {δ : ℝ} (b : 0 < δ) :
    let X := shiftedMark (β^2/4) 0 D
    ∀ᶠ n in atTop, ∀ v : ℕ → ℝ, (∀ j, v j ∈ Set.Icc (1:ℝ) 2) →
      |tensorGain n Γ β γ X v - ringFree Γ β X - idealAvg Γ hb γ D X W n v| <
        2*samplingBill (β^2) t m + δ := by
  intro X
  obtain ⟨ε,e,y⟩ := frame_tolerance β D b
  obtain ⟨r,c,l,u,g⟩ := annealed_gap hg hb h d w a e
  let C := 2*gridBill β D
  have f := ((((volume_exp_zero l ((m:ℝ)^2)).mul_const C).const_add
    (2*samplingBill (β^2) t m + 2*(frameCost β D*ε))).add
    ((volume_exp_zero u 1).mul_const C)).add ((volume_exp_zero one_pos 4).mul_const C)
  simp only [one_mul,mul_one,zero_mul,add_zero] at f
  filter_upwards [g,f.eventually (gt_mem_nhds (add_lt_add_right y
    (2*samplingBill (β^2) t m)))] with n p q v j
  exact (p v j).trans_lt q

theorem selected_grids (hg : 0 ≤ Γ) (hb : 0 < β) (h : γ < 1/2)
    (d : D ∈ optimizerSet β (physicalF Γ β) 0)
    (s : SelectedArray Γ β γ (shiftedMark (β^2/4) 0 D) N v ρ) {δ : ℝ} (b : 0 < δ) :
    let X := shiftedMark (β^2/4) 0 D
    ∀ᶠ m in atTop, ∀ W : CovPanel m → ℝ, WickExtension m W →
      ∀ ν, Hierarchy (overlapMarginal ρ) m ν →
        ∀ᶠ i in atTop, |modelGain Γ β γ X N v i - scalarGrid Γ hb D X W ν| < δ := by
  intro X
  have := ring_prob hg hb X
  obtain ⟨t,a,u⟩ := sampling_tolerance (show 0 < δ/5 by positivity) (β^2)
  filter_upwards [eventually_gt_atTop 0,u] with m p q W w ν y
  have : NeZero m := ⟨p.ne'⟩
  have f : Tendsto (fun i => idealAvg Γ hb γ D X W (N i) (v i)) atTop
      (𝓝 (∫ z, scalarSample hb D (ringLaw Γ β X) W z ∂ν)) :=
    hierarchy_integral hg hb s y _ (scalar_sample_cont hb D w)
  filter_upwards [s.matched.1.1.eventually (gap_eventually hg hb h d w a
    (show 0 < δ/5 by positivity)),(Metric.tendsto_nhds.mp f (δ/5) (by positivity))] with i j r
  have g := j (v i) (s.matched.1.2.1 i).2.1
  rw [Real.dist_eq] at r
  unfold modelGain scalarGrid
  rw [← sub_sub]
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add g r).trans (by linarith))

-- REPORTS
end SK
end
end
#check SK.frame_tolerance
#print axioms SK.frame_tolerance
#check SK.gap_eventually
#print axioms SK.gap_eventually
#check SK.selected_grids
#print axioms SK.selected_grids
