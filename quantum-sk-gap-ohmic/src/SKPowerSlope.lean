module
public import SKOneReplica

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X : Kern}

theorem full_slope_mean (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (ha : ∀ j, a j ∈ Set.Icc (1:ℝ) 2) (γ : ℝ) (X : Kern) (J : Sample n) (k : ℕ) :
    let B := commonBath Γ β γ X a J
    Integrable (fun z => sourceSlope β γ k z (B z)) (powerLaw n) ∧
    Integrable (fun z => powerGap β (k+1) (B z)) (powerLaw n) ∧
    (∫ z, sourceSlope β γ k z (B z) ∂powerLaw n) =
      a k * (powerScale n k γ)^2 * ∫ z, powerGap β (k+1) (B z) ∂powerLaw n := by
  intro B
  have := cavity_prob hg hb X J
  have u : ∀ᵐ z ∂powerLaw n, IsProbabilityMeasure (B z) := by
    filter_upwards [(common_average hn).1] with z t
    exact reweight_prob _ ⟨common_meas β γ a z,_,fun p => (common_price hn a ha z t β γ p).2⟩
  let A := fun z : PowerDraw n => cavityScore β k (0:Fin 1) (fun _ => 1) (z k) (B z)
  let C := fun z : PowerDraw n => cavityPairing β (k+1) (0:Fin 1) (fun _ => 1) (B z)
  have l : Integrable A (powerLaw n) :=
    cavity_score_int (μ:=cavityBath Γ β X J) hn β γ ha k _ (tame_const 1)
  have b : Integrable C (powerLaw n) :=
    cavity_pair_int (μ:=cavityBath Γ β X J) hn β γ ha (k+1) _ (tame_const 1)
  have v : (fun z => powerScale n k γ * A z) =ᵐ[powerLaw n] fun z => sourceSlope β γ k z (B z) := by
    filter_upwards [u] with z r
    rw [sourceSlope,← one_score β k z]
  have w : C =ᵐ[powerLaw n] fun z => powerGap β (k+1) (B z) := by
    filter_upwards [u] with z r
    exact one_pairing β _
  refine ⟨(l.const_mul _).congr v,b.congr w,?_⟩
  have i : (∫ z, A z ∂powerLaw n) = powerScale n k γ * a k * ∫ z, C z ∂powerLaw n :=
    full_replica_parts hg hb hn ha γ X J k _ (tame_const 1)
  rw [← integral_congr_ae v,← integral_congr_ae w,integral_const_mul,i]
  ring

theorem full_slope_bound (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (ha : ∀ j, a j ∈ Set.Icc (1:ℝ) 2) (γ : ℝ) (X : Kern) (J : Sample n) (k : ℕ) :
    |∫ z, sourceSlope β γ k z (commonBath Γ β γ X a J z) ∂powerLaw n| ≤
      4 * (powerScale n k γ)^2 := by
  rw [(full_slope_mean hg hb hn ha γ X J k).2.2,abs_mul,abs_mul,abs_of_nonneg (zero_le_one.trans (ha k).1),
    abs_of_nonneg (sq_nonneg (powerScale n k γ))]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right (ha k).2 (sq_nonneg _))
    (show |∫ z, powerGap β (k+1) (commonBath Γ β γ X a J z) ∂powerLaw n| ≤ 2 from ?_)
    (abs_nonneg _) (by positivity)).trans_eq (by ring)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C:=2) ?_).trans_eq (by simp)
  filter_upwards [(common_average hn).1] with z r
  have := cavity_prob hg hb X J
  have : IsProbabilityMeasure (commonBath Γ β γ X a J z) :=
    reweight_prob _ ⟨common_meas β γ a z,_,fun p => (common_price hn a ha z r β γ p).2⟩
  rw [Real.norm_eq_abs]
  exact power_gap_cap _ _

-- REPORTS
end SK
end
end
#check SK.full_slope_mean
#print axioms SK.full_slope_mean
#check SK.full_slope_bound
#print axioms SK.full_slope_bound
