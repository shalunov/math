import IU234Density

/-! Dyadic counts for the exact tape and normalized words of §2.3.4. -/
noncomputable section
open Filter Topology Function Set
namespace IU234.Placement

def edge (k : ℕ) : ℕ := 2^k - 1

@[simp] theorem edge_zero : edge 0 = 0 := rfl

theorem edge_succ (k : ℕ) : edge (k+1) = edge k + 2^k := by
  have : 0 < (2:ℕ)^k := pow_pos (by decide) _
  unfold edge
  rw [pow_succ]
  omega

theorem edge_strict : StrictMono edge := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [edge_succ]
  exact Nat.lt_add_of_pos_right (pow_pos (by decide) _)

theorem cell {b : ℕ → ℕ} (hb : StrictMono b) (h0 : b 0 = 0) (n : ℕ) :
    ∃ k, b k ≤ n ∧ n < b (k+1) := by
  have ex : ∃ k, n < b (k+1) := ⟨n, Nat.lt_of_succ_le (hb.id_le _)⟩
  refine ⟨Nat.find ex, ?_, Nat.find_spec ex⟩
  generalize heq : Nat.find ex = k
  cases k with
  | zero => simp [h0]
  | succ k => exact le_of_not_gt (Nat.find_min ex (show k < Nat.find ex by omega))

theorem to_word (n : ℕ) : ∃ k, ∃ i : Fin (2^k), n = edge k + i.val := by
  obtain ⟨k,lo,hi⟩ := cell edge_strict edge_zero n
  rw [edge_succ] at hi
  exact ⟨k, ⟨n-edge k, by omega⟩, (Nat.add_sub_of_le lo).symm⟩

def tally (x y : Tape) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, if x i ≠ y i then (1:ℝ) else 0

def ratio (x y : Tape) (k : ℕ) := hamming k (blocks x k) (blocks y k)

theorem Ed_tally (x y : Tape) :
    Ed x y ↔ Tendsto (fun n => tally x y n / n) atTop (𝓝 0) := by
  classical
  simp only [Ed,densityZero,tally,Finset.sum_boole,Set.mem_ofPred_eq]

theorem tally_nonneg (x y : Tape) (n : ℕ) : 0 ≤ tally x y n :=
  Finset.sum_nonneg fun _ _ => by split <;> norm_num

theorem tally_mono (x y : Tape) : Monotone (tally x y) :=
  fun _ _ h => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
    fun _ _ _ => by split <;> norm_num

theorem ratio_nonneg (x y : Tape) (k : ℕ) : 0 ≤ ratio x y k := by
  unfold ratio hamming
  positivity

theorem tally_succ (x y : Tape) (k : ℕ) :
    tally x y (edge (k+1)) = tally x y (edge k) + ratio x y k * 2^k := by
  rw [edge_succ, tally, Finset.sum_range_add]
  unfold ratio hamming
  rw [div_mul_cancel₀ _ (by positivity)]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun i => if x (edge k+i) ≠ y (edge k+i)
    then (1:ℝ) else 0) (2^k), Finset.sum_boole]
  rfl

/-- A block costs at most the next cumulative count. -/
theorem endpoint_bound (x y : Tape) (k : ℕ) :
    ratio x y k * (2:ℝ)^k ≤ tally x y (edge (k+1)) := by
  rw [tally_succ]
  exact le_add_of_nonneg_left (tally_nonneg _ _ _)

/-- All full blocks after K contribute at most δ times their total length. -/
theorem full_bound (x y : Tape) {δ : ℝ} (hd : 0 ≤ δ) {K : ℕ}
    (h : ∀ k ≥ K, ratio x y k ≤ δ) {j : ℕ} (hj : K ≤ j) :
    tally x y (edge j) ≤ tally x y (edge K) + δ * (edge j : ℝ) := by
  induction j, hj using Nat.le_induction with
  | base => exact le_add_of_nonneg_right (by positivity)
  | succ j hj ih =>
    rw [tally_succ, edge_succ, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, mul_add, ← add_assoc]
    exact add_le_add ih (mul_le_mul_of_nonneg_right (h j hj) (by positivity))

/-- Including a last partial block costs at most a factor three, even at n=1. -/
theorem partial_bound (x y : Tape) {δ : ℝ} (hd : 0 ≤ δ) {K : ℕ}
    (h : ∀ k ≥ K, ratio x y k ≤ δ) {n : ℕ} (hn : 0 < n) (hk : edge K ≤ n) :
    tally x y n ≤ tally x y (edge K) + δ * (3 * n : ℝ) := by
  obtain ⟨j,lo,hi⟩ := cell edge_strict edge_zero n
  have kj := edge_strict.le_iff_le.mp (hk.trans hi.le)
  have small : edge (j+1) ≤ 3*n := by
    rw [edge_succ]
    unfold edge at *
    omega
  exact (tally_mono x y hi.le).trans ((full_bound x y hd h kj).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left (by exact_mod_cast small) hd) _))

theorem dyadic (x y : Tape) : Ed x y ↔ Tendsto (ratio x y) atTop (𝓝 0) := by
  rw [Ed_tally]
  constructor
  · intro ht
    refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun k =>
      ha.trans_le (ratio_nonneg x y k), fun ε he => ?_⟩
    have inc : StrictMono (fun k => edge (k+1)) := fun _ _ h => edge_strict (Nat.succ_lt_succ h)
    filter_upwards [(ht.comp inc.tendsto_atTop).eventually
      (gt_mem_nhds (show (0:ℝ) < ε / 2 by positivity))] with k hk
    change tally x y (edge (k+1)) / (edge (k+1) : ℝ) < ε / 2 at hk
    have hp : 0 < (edge (k+1) : ℝ) := by
      exact_mod_cast (show 0 < edge (k+1) by simpa only [edge_zero] using edge_strict (Nat.zero_lt_succ k))
    have cut : (edge (k+1) : ℝ) ≤ 2 * (2:ℝ)^k := by
      exact_mod_cast (show edge (k+1) ≤ 2 * 2^k by unfold edge; rw [pow_succ]; omega)
    apply lt_of_mul_lt_mul_right _ (show (0:ℝ) ≤ 2^k by positivity)
    calc
      _ ≤ tally x y (edge (k+1)) := endpoint_bound x y k
      _ < ε / 2 * (edge (k+1) : ℝ) := (div_lt_iff₀ hp).mp hk
      _ ≤ ε / 2 * (2 * (2:ℝ)^k) := mul_le_mul_of_nonneg_left cut (by positivity)
      _ = ε * 2^k := by ring
  · intro ht
    refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun n =>
      ha.trans_le (div_nonneg (tally_nonneg _ _ _) (by positivity)), fun ε he => ?_⟩
    obtain ⟨K,hK⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds
      (show (0:ℝ) < ε / 6 by positivity)))
    have lim : Tendsto (fun n : ℕ => tally x y (edge K) / n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop (edge K), eventually_gt_atTop 0,
      lim.eventually (gt_mem_nhds (show (0:ℝ) < ε / 2 by positivity))] with n hk hn hsmall
    have pos : (0:ℝ) < n := by exact_mod_cast hn
    have b := partial_bound x y (show (0:ℝ) ≤ ε / 6 by positivity)
      (fun k h => le_of_lt (hK k h)) hn hk
    have a := (div_lt_iff₀ pos).mp (show tally x y (edge K) / (n:ℝ) < ε/2 from hsmall)
    exact (div_lt_iff₀ pos).mpr (by linarith)

end IU234.Placement
