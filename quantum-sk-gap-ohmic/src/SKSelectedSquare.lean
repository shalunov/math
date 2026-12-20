module
public import SKClusterWeight

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

def secondRead (x : ReplicaPanel 2) := (x (0,1)).val ^ 2

def liveSquare (Γ β γ : ℝ) (X : Kern) (a : ℕ → ℝ) (z : Combined n) :=
  staticSquare β (livePaths Γ β γ X a z)

def secondMass (ρ : ProbabilityMeasure ReplicaTape) :=
  ∫ z, z.val ^ 2 ∂overlapMarginal ρ

theorem second_cont : Continuous secondRead := by unfold secondRead;fun_prop

theorem live_square_eq (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (ha : ∀ j, a j ∈ Set.Icc (1:ℝ) 2) (γ : ℝ) (X : Kern) :
    sampleTest Γ β γ X a (fun x : Fin 2 → History n => secondRead (overlapPanel β x)) =ᵐ[combinedLaw n]
      liveSquare Γ β γ X a := by
  filter_upwards [live_ae hg hb hn γ ha X] with z hz
  have := hz.1
  exact sampled_integral (measurePreserving_finTwoArrow (livePaths Γ β γ X a z))
    (static_pow_tame β n 2).1

theorem live_square_int (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (ha : ∀ j, a j ∈ Set.Icc (1:ℝ) 2) (γ : ℝ) (X : Kern) :
    Integrable (liveSquare Γ β γ X a) (combinedLaw n) :=
  (sample_test_int hg hb hn ha γ X
    (pair_tame (compact_tame second_cont) (overlap_panel_meas β 2 n))).congr
    (live_square_eq hg hb hn ha γ X)

theorem second_map (ρ : ProbabilityMeasure ReplicaTape) :
    secondMass ρ = ∫ x, pairRead x 0 1 ^ 2 ∂ρ.toMeasure := by
  have t : Continuous (fun z : ↥Band => z.val ^ 2) := by fun_prop
  rw [secondMass,overlapMarginal,integral_map
    (show Measurable (fun x : ReplicaTape => x (0,1)) from measurable_pi_apply _).aemeasurable
    t.aestronglyMeasurable]
  rfl

theorem selected_square (hg : 0 ≤ Γ) (hb : 0 < β) (s : SelectedArray Γ β γ X N v ρ) :
    Tendsto (fun i => ∫ z, liveSquare Γ β γ X (v i) z ∂combinedLaw (N i)) atTop
      (𝓝 (secondMass ρ)) := by
  rw [second_map]
  refine (s.sample Fin.val Fin.val_injective secondRead second_cont).congr' ?_
  filter_upwards with i
  obtain ⟨hn,ha,_⟩ := s.matched.1.2.1 i
  exact integral_congr_ae (live_square_eq hg hb hn ha γ X)

theorem scalar_test_threshold (hg : 0 ≤ Γ) (hb : 0 < β) {u : ℝ} (hu : 0 < u) :
    ∃ w : ℝ, 0 < w ∧ ∀ n : ℕ, 0 < n → ∀ X : Kern, ∀ μ : Measure (History n),
    IsProbabilityMeasure μ → (μ.prod μ).real (nonstaticEvent β w n) ≤ w →
      u ≤ rowTest Γ β X μ → w^3 ≤ staticSquare β μ := by
  obtain ⟨w,y,h⟩ := scalar_test_small hg hb hu
  refine ⟨w,y,?_⟩
  intro n hn X μ hm c g
  have j : w ≤ (μ.prod μ).real (scalarEvent β w n) := by
    by_contra! t
    exact (h n hn X μ hm c t.le).not_ge g
  have l : scalarEvent β w n ⊆ {z | w^2 ≤ staticCoord β z ^ 2} := by
    intro z hz
    exact (pow_le_pow_left₀ y.le (show w ≤ |staticCoord β z| from hz) 2).trans_eq (sq_abs _)
  rw [show w^3 = w^2 * w by ring]
  exact (mul_le_mul_of_nonneg_left (j.trans (measureReal_mono l (measure_ne_top _ _))) (sq_nonneg _)).trans
    (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
      (tame_int (static_pow_tame β n 2)) _)

-- REPORTS
end SK
end
end
#check SK.second_cont
#print axioms SK.second_cont
#check SK.live_square_eq
#print axioms SK.live_square_eq
#check SK.live_square_int
#print axioms SK.live_square_int
#check SK.second_map
#print axioms SK.second_map
#check SK.selected_square
#print axioms SK.selected_square
#check SK.scalar_test_threshold
#print axioms SK.scalar_test_threshold
