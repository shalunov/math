import IU234Base

/-! §2.3.4, Least-Supports.tex 851–865. Interval oscillations and the finite-weight obstruction. -/

open Set Filter Topology
noncomputable section
namespace IU234
variable {w : Weights}

def single (k : ℕ) (b : Bool) : Tape := fun i => if i = k then b else false

/-- The two possible reference outputs have a maximum distance on each nonempty interval. -/
def oscillation (u : Reading w) (h : Tape → Tape) (L : ℕ → ℕ) (sL : StrictMono L)
    (k : ℕ) : ℝ :=
  (Finset.Ico (L k) (L (k+1))).sup' (Finset.nonempty_Ico.mpr (sL k.lt_succ_self))
    (fun n => u.d n (h (single k false)) (h (single k true)))

def masked (b : ℕ → ℝ) (x y : Tape) (k : ℕ) : ℝ := if x k = y k then 0 else b k

private theorem reference (u : Reading w) (h : Tape → Tape) (k n : ℕ) (x y : Tape) :
    u.d n (h (single k (x k))) (h (single k (y k))) =
      if x k = y k then 0 else u.d n (h (single k false)) (h (single k true)) := by
  cases x k <;> cases y k <;> simp [Reading.d, dist_comm]

private theorem osc_bounds (u : Reading w) (h : Tape → Tape) (L : ℕ → ℕ) (sL : StrictMono L)
    (x y : Tape) (k : ℕ) :
    (∀ n, L k ≤ n → n < L (k+1) →
      u.d n (h (single k (x k))) (h (single k (y k))) ≤ masked (oscillation u h L sL) x y k) ∧
    (∃ n, L k ≤ n ∧ n < L (k+1) ∧
      masked (oscillation u h L sL) x y k = u.d n (h (single k (x k))) (h (single k (y k)))) := by
  constructor
  · intro n hl hu
    rw [reference, masked]
    split
    · exact le_rfl
    · exact Finset.le_sup' (fun i => u.d i (h (single k false)) (h (single k true)))
        (Finset.mem_Ico.mpr ⟨hl, hu⟩)
  · obtain ⟨n, hn, he⟩ := Finset.exists_mem_eq_sup' (Finset.nonempty_Ico.mpr (sL k.lt_succ_self))
      (fun i => u.d i (h (single k false)) (h (single k true)))
    refine ⟨n, (Finset.mem_Ico.mp hn).1, (Finset.mem_Ico.mp hn).2, ?_⟩
    rw [reference, masked, oscillation, he]

private theorem block_cover {L : ℕ → ℕ} (sL : StrictMono L) {K n : ℕ} (h : L K ≤ n) :
    ∃ k, K ≤ k ∧ L k ≤ n ∧ n < L (k+1) := by
  let k := Nat.findGreatest (fun j => L j ≤ n) n
  have hK : K ≤ n := sL.le_apply.trans h
  refine ⟨k, Nat.le_findGreatest hK h, Nat.findGreatest_spec (P := fun j => L j ≤ n) hK h, ?_⟩
  by_contra! hn
  exact Nat.findGreatest_is_greatest (P := fun j => L j ≤ n) (n := n) (k.lt_succ_self)
    (sL.le_apply.trans hn) hn

/-- For every pair of inputs, the output relation is exactly vanishing of the masked
interval oscillations. The estimates concern every coordinate of the entire interval. -/
theorem interval_criterion (u : Reading w) (h : Tape → Tape) (L : ℕ → ℕ) (sL : StrictMono L)
    (r : ℕ)
    (ht : ∀ k, r ≤ k → ∀ n, L k ≤ n → n < L (k+1) → ∀ x,
      u.d n (h x) (h (single k (x k))) ≤ eps k + eps (k+1)) (x y : Tape) :
    Tendsto (fun n => u.d n (h x) (h y)) atTop (𝓝 0) ↔
      Tendsto (masked (oscillation u h L sL) x y) atTop (𝓝 0) := by
  have err : Tendsto (fun k => eps k + eps (k+1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, add_zero] using
      eps_lim.add (eps_lim.comp (tendsto_add_atTop_nat 1))
  constructor
  · intro hf
    refine tendsto_order.mpr ⟨fun t ht' => Eventually.of_forall fun k => ?_, ?_⟩
    · obtain ⟨n, _, _, he⟩ := (osc_bounds u h L sL x y k).2
      rw [he]
      exact ht'.trans_le dist_nonneg
    intro t hpos
    have hpart : 0 < t / 3 := by linarith
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hf.eventually_lt_const hpart)
    filter_upwards [eventually_ge_atTop r, eventually_ge_atTop N, err.eventually_lt_const hpart]
      with k hr hk he
    obtain ⟨n, hn, hn', heq⟩ := (osc_bounds u h L sL x y k).2
    rw [heq]
    have htri : u.d n (h (single k (x k))) (h (single k (y k))) ≤
        u.d n (h x) (h y) + (u.d n (h x) (h (single k (x k))) +
          u.d n (h y) (h (single k (y k)))) := dist_triangle4_left _ _ _ _
    linarith only [htri, he, ht k hr n hn hn' x, ht k hr n hn hn' y,
      hN n (hk.trans (sL.le_apply.trans hn))]
  · intro hb
    refine tendsto_order.mpr ⟨fun t ht' => Eventually.of_forall fun _ => ht'.trans_le dist_nonneg, ?_⟩
    intro t hpos
    have hpart : 0 < t / 3 := by linarith
    obtain ⟨K, hK⟩ := eventually_atTop.mp ((eventually_ge_atTop r).and
      ((hb.eventually_lt_const hpart).and (err.eventually_lt_const hpart)))
    filter_upwards [eventually_ge_atTop (L K)] with n hn
    obtain ⟨k, hk, hl, hu⟩ := block_cover sL hn
    obtain ⟨hr, hm, he⟩ := hK k hk
    have htri : u.d n (h x) (h y) ≤ u.d n (h x) (h (single k (x k))) +
        u.d n (h y) (h (single k (y k))) +
        u.d n (h (single k (x k))) (h (single k (y k))) := dist_triangle4_right _ _ _ _
    linarith only [htri, he, ht k hr n hl hu x, ht k hr n hl hu y,
      ((osc_bounds u h L sL x y k).1 n hl hu).trans_lt hm]

/-- Thin an unbounded collection to the support of a finite-weight tape, with one
selected coordinate below each successive geometric budget. -/
theorem finite_weight_subsequence (w : Weights) (P : ℕ → Prop) (hp : ∃ᶠ k in atTop, P k) :
    ∃ (φ : ℕ → ℕ) (y : Tape), StrictMono φ ∧
      (∀ j, P (φ j) ∧ w.w (φ j) < eps j) ∧ (∀ i, y i = true ↔ i ∈ range φ) ∧ Ew w zero y := by
  classical
  obtain ⟨φ, hs, hφ⟩ := extraction_forall_of_frequently (fun j =>
    hp.and_eventually (w.small.eventually_lt_const (eps_pos j)))
  let y : Tape := fun i => if i ∈ range φ then true else false
  refine ⟨φ, y, hs, hφ, fun i => by simp [y], ?_⟩
  have hout : ∀ i ∉ range φ, cost w zero y i = 0 := by
    intro i hi
    simp only [cost, zero, y, ite_eq_right hi, ite_true]
  have hin (j : ℕ) : (cost w zero y ∘ φ) j = w.w (φ j) := by
    simp [cost, zero, y]
  exact (hs.injective.summable_iff hout).mp
    (Summable.of_nonneg_of_le (fun j => by rw [hin]; exact (w.pos _).le)
      (fun j => by rw [hin]; exact (hφ j).2.le) eps_sum)

/-- Any positive obstruction to vanishing appears on a finite-weight disagreement. -/
theorem masked_vanishing (w : Weights) (b : ℕ → ℝ) (hb : ∀ k, 0 ≤ b k)
    (hsmall : ∀ x y, Ew w x y → Tendsto (masked b x y) atTop (𝓝 0)) :
    Tendsto b atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun t ht => Eventually.of_forall fun k => ht.trans_le (hb k), ?_⟩
  intro t ht
  by_contra hn
  obtain ⟨φ, y, hs, hφ, hy, he⟩ :=
    finite_weight_subsequence w (fun k => ¬b k < t) (not_eventually.mp hn)
  obtain ⟨j, hj⟩ := ((hsmall zero y he).comp hs.tendsto_atTop |>.eventually_lt_const ht).exists
  have hbit : y (φ j) = true := (hy _).mpr (mem_range_self j)
  apply (hφ j).1
  simpa only [Function.comp_apply, masked, zero, hbit, Bool.false_eq_true, ite_false] using hj

/-- A single coordinate reading is erased on the entire fused copy. -/
theorem obstruction (u : Reading w) (h : Tape → Tape) (L : ℕ → ℕ) (sL : StrictMono L)
    (hh : ∀ x y, Ew w x y ↔ Ew w (h x) (h y)) (r : ℕ)
    (ht : ∀ k, r ≤ k → ∀ n, L k ≤ n → n < L (k+1) → ∀ x,
      u.d n (h x) (h (single k (x k))) ≤ eps k + eps (k+1)) :
    ∀ x y, Tendsto (fun n => u.d n (h x) (h y)) atTop (𝓝 0) := by
  let b := oscillation u h L sL
  have hb (k : ℕ) : 0 ≤ b k := by
    have hmem : L k ∈ Finset.Ico (L k) (L (k+1)) :=
      Finset.mem_Ico.mpr ⟨le_rfl, sL k.lt_succ_self⟩
    exact dist_nonneg.trans (Finset.le_sup'
      (fun n => u.d n (h (single k false)) (h (single k true))) hmem)
  have hc := interval_criterion u h L sL r ht
  have hlim : Tendsto b atTop (𝓝 0) :=
    masked_vanishing w b hb fun x y he => (hc x y).mp (u.hom _ _ ((hh x y).mp he))
  intro x y
  apply (hc x y).mpr
  exact squeeze_zero (fun k => by unfold masked; split <;> first | exact le_rfl | exact hb k)
    (fun k => by unfold masked; split <;> first | exact le_rfl | exact hb k) hlim

end IU234
