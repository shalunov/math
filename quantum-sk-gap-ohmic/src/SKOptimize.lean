module
public import SKAtI

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {S T : Finset (Fin n)}

open Complex

def tiltRate (A : ℝ) := Real.log 2 / (8*(1+A))

theorem tilt_pos {A : ℝ} (ha : 0 < A) : 0 < tiltRate A :=
  div_pos (Real.log_pos (by norm_num)) (by positivity)

theorem choose_order {A x B : ℝ} (ha : 0 < A) {m : ℕ} (h : B ≤ (2:ℝ)^m - 1)
    (g : |x| * B ≤ 4) (hb : 0 ≤ B) :
    ∃ N : ℕ, N ≤ 2^m ∧ A * |x| * N ≤ 1/2 ∧ Real.exp (tiltRate A * B) ≤ 2^(N+1) := by
  let N := ⌊B/(8*(1+A))⌋₊
  have hp : 0 < 8*(1+A) := by positivity
  have j : (N:ℝ) ≤ B/(8*(1+A)) := Nat.floor_le (by positivity)
  have l : B/(8*(1+A)) < (N:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨N,Nat.floor_le_of_le ?_,?_,?_⟩
  · push_cast
    exact (div_le_self hb (by linarith)).trans (by linarith)
  · refine (mul_le_mul_of_nonneg_left j (by positivity : 0 ≤ A * |x|)).trans ?_
    rw [←mul_div_assoc,div_le_iff₀ hp]
    linarith [mul_le_mul_of_nonneg_left g ha.le]
  · have p := mul_le_mul_of_nonneg_right l.le (Real.log_pos (by norm_num : (1:ℝ)<2)).le
    rw [show tiltRate A * B = B / (8*(1+A)) * Real.log 2 by unfold tiltRate;ring]
    apply (Real.exp_le_exp.mpr p).trans_eq
    rw [←Nat.cast_succ,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]

theorem tilt_bound {D : ℂ} {A R x : ℝ} (ha : 0 < A) (m : ℕ) (h : ‖D‖ ≤ 1)
    (g : ∀ N : ℕ, N ≤ 2^m → ‖D‖ ≤ 3*(A * |x| * N)^N + (1/2:ℝ)^N) :
    ‖D * multB (tiltRate A) R m x‖ ≤ 8 := by
  rw [norm_mul,mult_norm]
  rcases le_total (barrier R m x).re 0 with he|he
  · have f := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (tilt_pos ha).le he)
    exact (mul_le_mul h f (Real.exp_pos _).le zero_le_one).trans (by norm_num)
  obtain ⟨N,hN,hx,hw⟩ := choose_order ha (barrier_cap R x m) (barrier_weight R x m) he
  have q := pow_le_pow_left₀ (by positivity : 0 ≤ A * |x| * N) hx N
  have v : ‖D‖ ≤ 4*(1/2:ℝ)^N := by linarith [g N hN]
  refine (mul_le_mul v hw (Real.exp_pos _).le (by positivity)).trans_eq ?_
  rw [div_pow,one_pow,pow_succ]
  field_simp
  ring

variable {Γ β h d : ℝ} (hg : 0 ≤ Γ) (hb : 0 < β) (hh : 0 ≤ h) (hd : 0 ≤ d)
  (he : h+d ≤ β)
include hg hb hh hd he

theorem diameter_tilt (R : ℝ) (m : ℕ) :
    ∀ᶠ n in atTop, ∀ x : ℝ, |x| ≤ R →
      ‖Dn n Γ β h d x * multB (tiltRate (rate Γ β)) R m x‖ ≤ 8 := by
  have p : ∀ᶠ n in atTop, ∀ N ∈ range (2^m+1), admissible Γ β N n ∧
      polyDiff Γ β n h d R N ≤ (1/2:ℝ)^N := by
    apply (eventually_all_finset _).mpr
    intro N _
    exact (large_volume _ _ _).and ((poly_diff_limit hg hb h d R N).eventually
      (ge_mem_nhds (by positivity)))
  filter_upwards [p,eventually_gt_atTop 0] with n hn hn' x hx
  apply tilt_bound (rate_pos Γ hb) m (tube_bound hn' Γ hh hd (by simp [slab,hb.le]))
  intro N hN
  have q := hn N (mem_range.mpr (Nat.lt_succ_of_le hN))
  exact (diameter_bound hg hb.le hh hd he q.1 hx).trans (add_le_add le_rfl q.2)

-- REPORTS
end SK
end
end
#check SK.tilt_pos
#print axioms SK.tilt_pos
#check SK.choose_order
#print axioms SK.choose_order
#check SK.tilt_bound
#print axioms SK.tilt_bound
#check SK.diameter_tilt
#print axioms SK.diameter_tilt
