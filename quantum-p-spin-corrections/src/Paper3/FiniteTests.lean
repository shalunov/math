module

public import Paper3.TestTail
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
namespace Paper3.Cut
variable {p n : ℕ} {t : ℝ}
open scoped Classical
local notation "d" => High.dist
open Interp Thermo
variable {μ : Measure Loop} [IsFiniteMeasure μ] {δ : ℝ}
theorem finite_tests (hm : 0 < μ.real Set.univ) {ι : Type} [Fintype ι] [Nonempty ι]
    {F : ι → Loop → ℝ} (hf : ∀ i, B (F i)) (hδ : 0 < δ)
    {E : (n : ℕ) → Set (Paths n)}
    (h : ∀ n : ℕ, 0 < n → ∀ ω ∈ E n, ∃ i, avg μ (F i)+δ ≤ sampleAvg (F i) ω) :
    ∃ I : ℝ, 0 < I ∧ ∀ᶠ n in atTop,
      (law μ n).real (E n) ≤ Real.exp (n*(Real.log (μ.real Set.univ)-I)) := by
  choose c hc ht using fun i => test_tail hm (hf i) hδ
  obtain ⟨i,_,hi⟩ := exists_min_image univ c univ_nonempty
  have hp := half_pos (hc i)
  refine ⟨_,hp,?_⟩
  have hh : Tendsto (fun n : ℕ => Real.log (Fintype.card ι)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,hh.eventually_le_const hp] with n hn hl
  let A (j : ι) := {ω : Paths n | avg μ (F j)+δ ≤ sampleAvg (F j) ω}
  have hs : E n ⊆ ⋃ j ∈ univ, A j := fun ω hω => by
    obtain ⟨j,hj⟩ := h n hn ω hω
    exact Set.mem_iUnion₂.mpr ⟨j,mem_univ _,hj⟩
  refine (measureReal_mono hs (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le univ A).trans ?_)
  calc
    _ ≤ ∑ _j : ι, Real.exp (n*(Real.log (μ.real Set.univ)-c i)) := by
      apply sum_le_sum
      intro j hj
      exact (ht j n hn).trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (sub_le_sub_left (hi j hj) _) (Nat.cast_nonneg n)))
    _ ≤ _ := by
      rw [sum_const,card_univ,nsmul_eq_mul,← Real.exp_log
        (show 0 < (Fintype.card ι:ℝ) by positivity),← Real.exp_add,Real.exp_le_exp]
      linarith [(div_le_iff₀ (by positivity : (0:ℝ)<n)).mp hl]

theorem finite_cells {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] (hm : 0 < μ.real Set.univ)
    {φ : Loop → X} (hφ : Measurable φ) (hδ : 0 < δ) :
    ∃ (j : Loop → ℕ) (x : ℕ → X) (k : ℕ), Measurable j ∧
      (∀ w, dist (φ w) (x (j w)) < δ) ∧ μ.real {w | k ≤ j w} < δ*μ.real Set.univ := by
  let _ : Nonempty X := ⟨φ (false,0,fun _ => 0)⟩
  let x := TopologicalSpace.denseSeq X
  have hh (w : Loop) : ∃ n, dist (φ w) (x n) < δ :=
    (TopologicalSpace.denseRange_denseSeq X).exists_dist_lt _ hδ
  let j := fun w => Nat.find (hh w)
  have hj : Measurable j := Measurable.find (f:=fun n _ => n)
    (fun _ => measurable_const) (fun i => measurableSet_lt
      (hφ.dist measurable_const) measurable_const) hh
  let S (k : ℕ) := {w | j w < k}
  have hu : ⋃ k, S k = Set.univ := Set.eq_univ_of_forall fun w =>
    Set.mem_iUnion.mpr ⟨j w+1,Nat.lt_succ_self _⟩
  have ht := tendsto_measure_iUnion_atTop (μ:=μ)
    (show Monotone S from fun _ _ h _ hx => lt_of_lt_of_le hx h)
  rw [hu] at ht
  have hl := (ENNReal.tendsto_toReal (measure_ne_top μ Set.univ)).comp ht
  obtain ⟨k,hk⟩ := (hl.eventually_const_lt
    (show μ.real Set.univ-δ*μ.real Set.univ < μ.real Set.univ by linarith [mul_pos hδ hm])).exists
  refine ⟨j,x,k,hj,fun w => Nat.find_spec (hh w),?_⟩
  rw [show {w | k ≤ j w} = (S k)ᶜ by ext w; simp [S],
    measureReal_compl (measurableSet_lt hj measurable_const)]
  exact sub_lt_comm.mp hk
end Paper3.Cut
