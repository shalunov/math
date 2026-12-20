module
public import SKProbeClosure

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

theorem supported_grid (μ : ProbabilityMeasure (GridSpace β)) :
    ∀ᵐ z ∂(μ : Measure (GridSpace β)), ∀ U : Set (GridSpace β), IsOpen U → z ∈ U → (μ : Measure (GridSpace β)) U ≠ 0 := by
  have a : ∀ᵐ z ∂(μ : Measure (GridSpace β)), ∀ U ∈ TopologicalSpace.countableBasis (GridSpace β),
      (μ : Measure (GridSpace β)) U = 0 → z ∉ U := by
    apply (ae_ball_iff (TopologicalSpace.countable_countableBasis _)).mpr
    intro U _
    by_cases e : (μ : Measure (GridSpace β)) U = 0
    · exact (show ∀ᵐ z ∂(μ : Measure (GridSpace β)), z ∉ U by simpa [ae_iff] using e).mono fun _ h _ => h
    exact Eventually.of_forall fun _ h => False.elim (e h)
  filter_upwards [a] with z hz
  intro U ho hu e
  obtain ⟨V,v,h,l⟩ := (TopologicalSpace.isBasis_countableBasis _).exists_subset_of_mem_open hu ho
  exact hz V v (measure_mono_null l e) h

theorem annealed_valid (hg : 0 ≤ Γ) (hb : 0 < β) (n : ℕ) :
    ∀ᵐ p ∂annealed n Γ β, valid β 0 p.count p.tape := by
  let f := fun p : History n => dyWeight 0 1 β 0 p.start p.count p.tape
  have m : Measurable f := histories fun x k =>
    density_meas 0 1 β x k (r := fun _ => 0) (z := id) measurable_const measurable_id
  apply annealed_ae hg hb.le
  · have e : {p : History n | valid β 0 p.count p.tape} = {p | f p ≠ 0} := by
      ext p
      simp only [f,Set.mem_ofPred_eq]
      by_cases h : valid β 0 p.count p.tape
      · rw [density_formula _ h]
        exact iff_of_true h (by positivity)
      rw [density_support _ h];simp [h]
    rw [e];exact (measurableSet_eq_fun m measurable_const).compl
  exact fun d => (closed_history d Γ β).mono fun _ h => h.1

def excessive (β : ℝ) (m n : ℕ) (r : ℝ) : Set (History n) :=
  ⋃ i : Cell m, tooMany n (Ioc (lo β i) (hi β i)) r

theorem excessive_small (hg : 0 ≤ Γ) (hb : 0 < β) (m : ℕ) {δ : ℝ} (hd : 0 < δ) :
    Tendsto (fun n => (annealed n Γ β).real (excessive β m n (Γ*widthD β m+δ)))
      atTop (𝓝 0) := by
  obtain ⟨c,hc,h⟩ := activity_speed hg hb (widthD β m) δ hd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (volume_exp_zero hc (2^m)) (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  apply annealed_le hg hb.le (MeasurableSet.iUnion fun i : Cell m =>
    many_meas n (measurableSet_Ioc (a := lo β i) (b := hi β i)) _)
  intro d
  have := gibbs_probability d hg hb.le
  exact (measureReal_iUnion_fintype_le _).trans
    ((sum_le_sum (s := Finset.univ) (fun i _ => h n d _ (box_arc hb i))).trans_eq (by simp [Cell]))

def lTick (hb : 0 < β) {m : ℕ} (i : Cell m) : Tick β :=
  ⟨lo β i,⟨(endpoints hb i).1,(endpoints hb i).2.1.le.trans (endpoints hb i).2.2⟩,⟨m,i.val⟩,rfl⟩

def tubeGrid (hb : 0 < β) (z : GridSpace β) (m : ℕ) (δ : ℝ) :=
  ⋂ i : Cell m, ⋂ j : Cell m, {w | |readQ w (lTick hb i) (lTick hb j) -
      readQ z (lTick hb i) (lTick hb j)| < δ}

theorem tubeGrid_open (hb : 0 < β) (z : GridSpace β) (m : ℕ) (δ : ℝ) :
    IsOpen (tubeGrid hb z m δ) :=
  isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ =>
    isOpen_lt (((read_cont _ _).sub continuous_const).abs) continuous_const

-- REPORTS
end SK
end
end
#check SK.supported_grid
#print axioms SK.supported_grid
#check SK.annealed_valid
#print axioms SK.annealed_valid
#check SK.excessive_small
#print axioms SK.excessive_small
#check SK.tubeGrid_open
#print axioms SK.tubeGrid_open
