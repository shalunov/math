module

public import Paper3.HullUpper
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace Paper3.Lap
open Cut Thermo
attribute [local instance] PiCountable.metricSpace
variable {n p : ℕ} {β Γ : ℝ}
open Interp
variable {m : Measure Loop} [IsFiniteMeasure m] {r : ℝ}
variable {E : Set (Paths n)}

def price (β : ℝ) (n : ℕ) := Real.exp 1 + (area β).real Set.univ*(n+1:ℝ)
def Small (p : ℕ) (β : ℝ) (E : Set (Paths n)) :=
  ∀ w ∈ E, ∀ v ∈ E, (∫ z, |crossQ w v z|^(p-2) ∂area β) ≤ 1

theorem joint_B (n p : ℕ) (hβ : 0 ≤ β) : B (jointWeight (n:=n) p β) := by
  have hm := ((raw_pair_meas n p β).stronglyMeasurable.integral_prod_right'
    (ν:=disorder n p)).measurable
  simp only [rawPair,joint_expect] at hm
  apply B.of_bound hm
  exact fun z => (abs_of_nonneg (by unfold jointWeight weight; positivity)).trans_le
    (joint_upper p hβ z)

theorem sign_average (hp : 2 ≤ p) (hn : 0 < n) (hc : Small p β E)
    (v : Paths n) (hv : v ∈ E) (w : Paths n) :
    (∑ s : Spin n, E.indicator (fun u => jointWeight p β (u,v)) (turns s w)) ≤
      2^n * (price β n * weight p β v * (hull E).indicator (weight p β) w) := by
  by_cases hw : w ∈ hull E
  · rw [Set.indicator_of_mem hw]
    let F (s : Spin n) := Real.exp 1 + ∫ z, quadraticWeight (turns s w) v z ∂area β
    have hh (s : Spin n) (_ : s ∈ univ) :
        E.indicator (fun u => jointWeight p β (u,v)) (turns s w) ≤ weight p β w * weight p β v * F s := by
      by_cases h : turns s w ∈ E
      · rw [Set.indicator_of_mem h,jointWeight,weight_turn]
        exact mul_le_mul_of_nonneg_left (cross_exp hp β _ _ (hc _ h _ hv))
          (by unfold weight;positivity)
      rw [Set.indicator_of_notMem h]
      exact mul_nonneg (by unfold weight;positivity)
        (add_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => (Real.exp_pos _).le))
    refine (sum_le_sum hh).trans ?_
    rw [← mul_sum]
    have ht : ∑ s, F s ≤ 2^n * price β n := by
      unfold F price
      rw [sum_add_distrib,sum_const,card_univ,card_spin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,
        ← integral_finsetSum _ (fun s _ => quadratic_int (turns s w) v β)]
      have hi := integral_mono (μ:=area β)
        (integrable_finsetSum univ (fun s _ => quadratic_int (turns s w) v β))
        (integrable_const _) (fun z => quadratic_sum hn w v z)
      rw [integral_const,smul_eq_mul] at hi
      linarith
    exact (mul_le_mul_of_nonneg_left ht (by unfold weight; positivity :
      0 ≤ weight p β w * weight p β v)).trans_eq (by ring)
  have hh (s : Spin n) : turns s w ∉ E := fun h => hw ⟨s,h⟩
  simp only [Set.indicator_of_notMem hw,Set.indicator_of_notMem (hh _),sum_const_zero,
    mul_zero,le_refl]
end Paper3.Lap
