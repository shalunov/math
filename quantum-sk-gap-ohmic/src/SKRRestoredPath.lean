module
public import SKRGaussian

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1100000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

def unweightedPair (Γ β : ℝ) (J : Sample n) :=
  (deletedGibbs Γ β J).prod (freeLoops 1 Γ β)

def restoredPair (Γ β : ℝ) (J : Sample n) (g : Fin n → ℝ) :=
  reweight (unweightedPair Γ β J) (rowAction β g)

theorem pair_before_prob (hg : 0 ≤ Γ) (hb : 0 < β) (J : Sample n) :
    IsProbabilityMeasure (unweightedPair Γ β J) := by
  have := free_prob hg hb n
  have := free_prob hg hb 1
  have z : IsProbabilityMeasure (deletedGibbs Γ β J) := reweight_prob _ (bath_action_tame β J)
  unfold unweightedPair
  infer_instance

theorem pair_after_prob (hg : 0 ≤ Γ) (hb : 0 < β) (J : Sample n) (g : Fin n → ℝ) :
    IsProbabilityMeasure (restoredPair Γ β J g) := by
  have := pair_before_prob hg hb J
  exact reweight_prob _ (row_action_tame β g)

theorem pair_normalize (hg : 0 ≤ Γ) (hb : 0 < β) (J : Sample n) (g : Fin n → ℝ) :
    expoZ (unweightedPair Γ β J) (rowAction β g) =
      ∫ p, restoreMass Γ β g p ∂deletedGibbs Γ β J := by
  have := free_prob hg hb 1
  have := (restore_positive hg hb J g).1
  exact integral_prod _ (tame_int (tame_exp (row_action_tame β g)))

theorem pair_ratio (hg : 0 ≤ Γ) (hb : 0 < β) (J : Sample n) (g : Fin n → ℝ)
    {F : Rail (n+1) → ℝ} (f : Tame F) :
    (∫ z, F (stitch β z) ∂restoredPair Γ β J g) = physicalRatio Γ β J g F := by
  have := pair_before_prob hg hb J
  have := free_prob hg hb 1
  have := (restore_positive hg hb J g).1
  have r := row_action_tame β g
  have t := tame_mul (tame_exp r) (pair_tame (r:=stitch β) f (stitch_m β))
  rw [restoredPair,reweight_int r,pair_normalize hg hb,physicalRatio,unweightedPair,
    integral_prod _ (tame_int t)]
  congr 1
  apply integral_congr_ae
  filter_upwards with p
  rw [restoreSite,reweight_int (tame_row r p),restoreMass,rawSite,
    mul_div_cancel₀ _ (expo_pos (tame_row r p)).ne']

theorem restore_path_law (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n) (g : Sample (n+1)) :
    (gibbsLoops (energy g) Γ β).map (rail β) =
      (restoredPair Γ β (bathBonds g) (freshRow g)).map (stitch β) := by
  have := gibbs_probability (energy g) hg hb.le
  have := pair_after_prob hg hb (bathBonds g) (freshRow g)
  ext U m
  let F := U.indicator (1 : Rail (n+1) → ℝ)
  have f : Tame F := ⟨measurable_const.indicator m,1,fun z => by
    by_cases h : z ∈ U <;> simp [F,h]⟩
  have e := (restore_original hg hb hn g f).trans (pair_ratio hg hb _ _ f).symm
  rw [← integral_map (rail_m _).aemeasurable f.1.aestronglyMeasurable,
    ← integral_map (stitch_m _).aemeasurable f.1.aestronglyMeasurable] at e
  unfold F at e
  rw [integral_indicator_one m,integral_indicator_one m] at e
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp e

-- REPORTS
end SK
end
end
#check SK.pair_before_prob
#print axioms SK.pair_before_prob
#check SK.pair_after_prob
#print axioms SK.pair_after_prob
#check SK.pair_normalize
#print axioms SK.pair_normalize
#check SK.pair_ratio
#print axioms SK.pair_ratio
#check SK.restore_path_law
#print axioms SK.restore_path_law
