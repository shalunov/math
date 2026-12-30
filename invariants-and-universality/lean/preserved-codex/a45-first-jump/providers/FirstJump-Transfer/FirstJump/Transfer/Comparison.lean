import FirstJump.Transfer.Cover
import Mathlib.NumberTheory.Real.Irrational

namespace FirstJump.Transfer
open Set MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section

/-- A normalized approximation. Rationality and the oracle program realizing
each entry are kept separately, so the estimates can use real arithmetic. -/
structure Approx (a : ℕ → ℝ) (α : ℝ) : Prop where
  start : a 0 = 0
  inc : Monotone a
  below : ∀ n, a n < α
  limit : Tendsto a atTop (𝓝 α)
  bound : α ≤ 1

variable {a b x : ℕ → ℝ} {α β c : ℝ}

def nodes (a b : ℕ → ℝ) (c : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => max (nodes a b c n) (b n) + (a (n+1) - a n) / c

def left (a b : ℕ → ℝ) (c : ℝ) (n : ℕ) := max (nodes a b c n) (b n)

def bad (a b : ℕ → ℝ) (c : ℝ) :=
  ⋃ n, Ioo (left a b c n) (nodes a b c (n+1))

theorem bad_cost (ha : Approx a α) (b : ℕ → ℝ) (hc : 0 < c) :
    volume (bad a b c) ≤ ENNReal.ofReal (1 / c) := by
  refine (measure_iUnion_le _).trans ?_
  have eq (n : ℕ) : volume (Ioo (left a b c n) (nodes a b c (n+1))) =
      ENNReal.ofReal ((a (n+1) - a n) / c) := by
    rw [Real.volume_Ioo,nodes,left,add_sub_cancel_left]
  simp_rw [eq]
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun n => ?_
  have tel : (∑ i ∈ Finset.range n, ENNReal.ofReal ((a (i+1) - a i) / c)) =
      ENNReal.ofReal (a n / c) := by
    induction n with
    | zero => simp [ha.start]
    | succ n ih =>
      rw [Finset.sum_range_succ,ih, ← ENNReal.ofReal_add
        (div_nonneg (ha.start ▸ ha.inc (Nat.zero_le n)) hc.le)
        (div_nonneg (sub_nonneg.mpr (ha.inc n.le_succ)) hc.le), ← add_div,
        add_sub_cancel]
  rw [tel]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ((ha.below n).le.trans ha.bound) hc.le)

structure Grid (x a : ℕ → ℝ) (β c : ℝ) : Prop where
  start : x 0 = 0
  inc : Monotone x
  below : ∀ n, x n < β
  limit : Tendsto x atTop (𝓝 β)
  slope : ∀ i j, i ≤ j → a j - a i ≤ c * (x j - x i)
  pos : 0 < c

theorem missed (ha : Approx a α) (hb : Approx b β) (hc : 0 < c)
    (hne : ∀ n, nodes a b c n ≠ β) (miss : β ∉ bad a b c) : Grid (nodes a b c) a β c := by
  let x := nodes a b c
  have step (n : ℕ) : x (n+1) = max (x n) (b n) + (a (n+1) - a n) / c := by
    simp only [x,nodes]
  have ge (n : ℕ) : max (x n) (b n) ≤ x (n+1) := by
    rw [step]
    exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr (ha.inc n.le_succ)) hc.le)
  have lt (n : ℕ) : x n < β := by
    induction n with
    | zero =>
      change 0 < β
      simpa only [hb.start] using hb.below 0
    | succ n ih =>
      rcases lt_or_gt_of_ne (hne (n+1)) with h|h
      · exact h
      exact (miss (mem_iUnion.mpr ⟨n,max_lt ih (hb.below n),h⟩)).elim
  refine ⟨rfl,monotone_nat_of_le_succ (fun n => (le_max_left _ _).trans (ge n)),lt,?_,?_,hc⟩
  · apply tendsto_order.2
    constructor
    · intro u hu
      obtain ⟨n,hn⟩ := (hb.limit.eventually (lt_mem_nhds hu)).exists
      filter_upwards [eventually_ge_atTop (n+1)] with m hm
      cases m with
      | zero => omega
      | succ m =>
        exact (show u < b n from hn).trans_le ((hb.inc (by omega : n ≤ m)).trans
          ((le_max_right _ _).trans (ge m)))
    · intro u hu
      exact Eventually.of_forall fun n => (lt n).trans hu
  · intro i j hij
    induction j, hij using Nat.le_induction with
    | base => simp
    | succ j _ ih =>
      change a (j+1) - a i ≤ c * (x (j+1) - x i)
      change a j - a i ≤ c * (x j - x i) at ih
      rw [step]
      have e := mul_div_cancel₀ (a (j+1) - a j) hc.ne'
      have g := mul_le_mul_of_nonneg_left (le_max_left (x j) (b j)) hc.le
      linarith

/-- The first strictly higher node determines a segment. Empty segments are
automatically skipped, even if there are many repetitions. -/
theorem segment (g : Grid x a β c) {q : ℝ} (hq : q ∈ Ico 0 β) :
    ∃ n, x n ≤ q ∧ q < x (n+1) := by
  have ex : ∃ n, q < x n := (g.limit.eventually (lt_mem_nhds hq.2)).exists
  have u := Nat.find_spec ex

  cases e : Nat.find ex with
  | zero => rw [e,g.start] at u; exact (hq.1.not_gt u).elim
  | succ n =>
    refine ⟨n,le_of_not_gt (Nat.find_min ex (by omega : n < Nat.find ex)),?_⟩
    rwa [e] at u

def chord (x a : ℕ → ℝ) (n : ℕ) (q : ℝ) :=
  a n + (a (n+1) - a n) / (x (n+1) - x n) * (q - x n)

def interp (x a : ℕ → ℝ) (q : ℝ) :=
  open Classical in
  if he : ∃ n, x n ≤ q ∧ q < x (n+1) then chord x a (Nat.find he) q else 0

theorem interp_eq (g : Grid x a β c) {q : ℝ} {n : ℕ} (hl : x n ≤ q) (hu : q < x (n+1)) :
    interp x a q = chord x a n q := by
  classical
  have e : ∃ i, x i ≤ q ∧ q < x (i+1) := ⟨n,hl,hu⟩
  rw [interp,dite_eq_left e]
  have h := Nat.find_spec e
  have eq : Nat.find e = n := by
    rcases lt_trichotomy (Nat.find e) n with t|t|t
    · exact (h.2.not_ge ((g.inc t).trans hl)).elim
    · exact t
    · exact (hu.not_ge ((g.inc t).trans h.1)).elim
  rw [eq]

private theorem chord_slope (ha : Approx a α) (g : Grid x a β c)
    {n : ℕ} (hn : x n < x (n+1)) {q t : ℝ} (ht : q ≤ t) :
    chord x a n q ≤ chord x a n t ∧
    chord x a n t - chord x a n q ≤ c * (t - q) := by
  let m := (a (n+1) - a n) / (x (n+1) - x n)
  have hp : 0 ≤ m := div_nonneg (sub_nonneg.mpr (ha.inc n.le_succ)) (sub_nonneg.mpr hn.le)
  have hu : m ≤ c := (div_le_iff₀ (sub_pos.mpr hn)).mpr (g.slope n (n+1) n.le_succ)
  have e : chord x a n t - chord x a n q = m * (t-q) := by unfold chord m; ring
  exact ⟨sub_nonneg.mp (e.symm ▸ mul_nonneg hp (sub_nonneg.mpr ht)),
    e.trans_le (mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr ht))⟩

theorem sides (ha : Approx a α) (g : Grid x a β c) {n : ℕ} {q : ℝ}
    (hl : x n ≤ q) (hu : q < x (n+1)) :
    (a n ≤ interp x a q ∧ interp x a q - a n ≤ c * (q - x n)) ∧
    (interp x a q ≤ a (n+1) ∧ a (n+1) - interp x a q ≤ c * (x (n+1) - q)) := by
  have hn := hl.trans_lt hu
  have l := chord_slope ha g hn hl
  have u := chord_slope ha g hn hu.le
  have l' : chord x a n (x n) = a n := by simp [chord]
  have u' : chord x a n (x (n+1)) = a (n+1) := by
    rw [chord,div_mul_cancel₀ _ (sub_pos.mpr hn).ne',add_sub_cancel]
  rw [l'] at l
  rw [u'] at u
  rw [interp_eq g hl hu]
  exact ⟨l,u⟩

theorem ordered (ha : Approx a α) (g : Grid x a β c) {q t : ℝ}
    (hq : q ∈ Ico 0 β) (ht : t ∈ Ico 0 β) (h : q ≤ t) :
    interp x a q ≤ interp x a t ∧ interp x a t - interp x a q ≤ c * (t - q) := by
  obtain ⟨i,li,ui⟩ := segment g hq
  obtain ⟨j,lj,uj⟩ := segment g ht
  rcases lt_trichotomy i j with lt|rfl|gt
  · obtain ⟨u,v⟩ := (sides ha g li ui).2
    obtain ⟨w,z⟩ := (sides ha g lj uj).1
    exact ⟨u.trans ((ha.inc lt).trans w),by linarith [g.slope (i+1) j lt]⟩
  · rw [interp_eq g li ui,interp_eq g lj uj]
    exact chord_slope ha g (li.trans_lt ui) h
  · exact (uj.not_ge (((g.inc gt).trans li).trans h)).elim

theorem endpoint (ha : Approx a α) (g : Grid x a β c) {q : ℝ} (hq : q ∈ Ico 0 β) :
    interp x a q < α ∧ α - interp x a q ≤ c * (β - q) := by
  obtain ⟨i,l,u⟩ := segment g hq
  obtain ⟨a1,a2⟩ := (sides ha g l u).2
  refine ⟨a1.trans_lt (ha.below _),?_⟩
  apply le_of_tendsto (ha.limit.sub_const (interp x a q))
  filter_upwards [eventually_ge_atTop (i+1)] with j hj
  have p := mul_le_mul_of_nonneg_left (g.below j).le g.pos.le
  change a j - interp x a q ≤ _
  linarith [g.slope (i+1) j hj]

end
end FirstJump.Transfer
