import IUInduction

/-! Summable losses: an explicit geometric majorant at every stage. -/
noncomputable section
open Filter Topology
namespace ToralAbC.Symbolic.Rule
variable (e : Tolerances)

def loss (n : ℕ) : ℝ := 1 / (ell e n : ℝ)
theorem loss_pos (n : ℕ) : 0 < loss e n := by
  have hp : 0 < ell e n := lt_of_lt_of_le (by decide) (ell_two n e)
  unfold loss
  positivity

theorem quarter (n : ℕ) : loss e (n+1) ≤ (1/4 : ℝ)*loss e n := by
  have hN : (2:ℝ) ≤ (ell e n : ℝ) := by exact_mod_cast ell_two n e
  have hS : 9*(ell e n : ℝ)^2+2 ≤ (ell e (n+1) : ℝ) := by exact_mod_cast fast n e
  have hp : 0 < (ell e n : ℝ) := by linarith
  have hq : 0 < (ell e (n+1) : ℝ) := by nlinarith
  unfold loss
  field_simp
  nlinarith

theorem ell_tail (n : ℕ) : (∑' i, loss e (n + i + 1)) < loss e n := by
  have h : ∀ i, loss e (n+i+1) ≤ (1/4:ℝ)^i * loss e (n+1) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [← Nat.add_assoc n i 1,pow_succ',mul_assoc]
      exact (quarter e _).trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
    (by norm_num : (1:ℝ)/4 < 1)).mul_right (loss e (n+1))
  have hs := Summable.of_nonneg_of_le (fun i => (loss_pos e _).le) h hg.summable
  refine (hs.tsum_le_tsum h hg.summable).trans_lt ?_
  rw [hg.tsum_eq]
  linarith [quarter e n,loss_pos e n]

theorem margin_strict : StrictMono margin :=
  strictMono_nat_of_lt_succ fun n => by have := margin_double n; omega

theorem margin_big (n : ℕ) : 2^(8+n) ≤ margin n := by
  induction n with
  | zero =>
    exact le_trans (by decide : 2^(8+0) ≤ 257) (Nat.exists_infinite_primes 257).choose_spec.1
  | succ n ih =>
    rw [← Nat.add_assoc,pow_succ]
    have := margin_double n
    omega

theorem margin_sum : Summable (fun n => (1:ℝ) / margin n) := by
  have h := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1)
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ h
  intro n
  rw [div_pow,one_pow]
  exact one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : n ≤ 8+n)) (margin_big n)))

theorem columns_multiple (n : ℕ) :
    height e n ^ 2 * (2 * margin (n+1) ^ 2) ∣ columns e n := by
  unfold columns
  rw [realized_rule,← realized n e]
  exact Expansion.width_multiple (shape n) (stripes e n) (Rows.count n (height e n))

theorem divisibility (n : ℕ) : 2 * stripes e n * margin (n+1) ^ 2 ∣ length e n := by
  obtain ⟨k,hk⟩ := columns_multiple e n
  unfold length
  rw [hk]
  exact ⟨height e n ^ 2*k,by ring⟩

theorem multiplicity (n : ℕ) : margin (n+1) ^ 2 ∣ length e n / height e n := by
  have hp := (phase e n).s.property
  obtain ⟨k,hk⟩ := columns_multiple e n
  have hd : length e n = height e n * (margin (n+1)^2 * (stripes e n*height e n*2*k)) := by
    unfold length
    rw [hk];ring
  rw [hd,Nat.mul_div_cancel_left _ hp]
  exact dvd_mul_right _ _

end ToralAbC.Symbolic.Rule
