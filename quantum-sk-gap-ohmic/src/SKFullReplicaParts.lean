module
public import SKBathPairing

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X : Kern}

theorem power_refresh_int (k : ℕ) {f : PowerDraw n → ℝ} (h : Integrable f (powerLaw n)) :
    (∫ z, f z ∂powerLaw n) =
    ∫ z, ∫ g, f (refreshPower k (z,g)) ∂tensorLaw n (k+1) ∂powerLaw n := by
  have r := refresh_power_law n k
  have j := h.1
  rw [← r.map_eq] at j
  exact (show (∫ z, f z ∂powerLaw n) =
    ∫ p, (f ∘ refreshPower k) p ∂(powerLaw n).prod (tensorLaw n (k+1)) by
    simpa only [r.map_eq,Function.comp_apply] using integral_map r.measurable.aemeasurable j).trans
      (integral_prod _ (r.integrable_comp_of_integrable h))

theorem full_replica_parts (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (ha : ∀ j, a j ∈ Set.Icc (1:ℝ) 2) (γ : ℝ) (X : Kern) (J : Sample n)
    (k : ℕ) (e : Fin m) {T : (Fin m → History n) → ℝ} (w : Tame T) :
    (∫ z, cavityScore β k e T (z k) (commonBath Γ β γ X a J z) ∂powerLaw n) =
      powerScale n k γ * a k * ∫ z, cavityPairing β (k+1) e T
        (commonBath Γ β γ X a J z) ∂powerLaw n := by
  have := cavity_prob hg hb X J
  let μ := cavityBath Γ β X J
  let A := fun z : PowerDraw n => cavityScore β k e T (z k) (commonBath Γ β γ X a J z)
  let B := fun z : PowerDraw n => cavityPairing β (k+1) e T (commonBath Γ β γ X a J z)
  have i : Integrable A (powerLaw n) := cavity_score_int (μ:=μ) hn β γ ha k e w
  have j : Integrable B (powerLaw n) := cavity_pair_int (μ:=μ) hn β γ ha (k+1) e w
  change (∫ z, A z ∂powerLaw n) = powerScale n k γ * a k * ∫ z, B z ∂powerLaw n
  rw [power_refresh_int k i,power_refresh_int k j,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [(common_average hn).1] with z r
  have t := conditional_power_parts hg hb hn ha γ X J r k (a k) e w
  simp only [Function.update_eq_self] at t
  have s (g : TensorSample n (k+1)) : refreshPower k (z,g) k = g := by simp [refreshPower]
  simp only [A,B,s]
  exact t

-- REPORTS
end SK
end
end
#check SK.power_refresh_int
#print axioms SK.power_refresh_int
#check SK.full_replica_parts
#print axioms SK.full_replica_parts
