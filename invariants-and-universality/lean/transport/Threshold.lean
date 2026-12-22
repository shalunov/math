module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A finite synchronized rounding kernel, independent of any transport duality. -/

public section
open scoped BigOperators Classical
namespace InvariantsUniversality.Transport.ThresholdRounding

/-- A finite normalized law of thresholds in the half-open unit interval. -/
structure ThresholdLottery where
  n : ℕ
  weight : Fin n → ℝ
  point : Fin n → ℝ
  nonnegative : ∀ i, 0 ≤ weight i
  normalized : ∑ i, weight i = 1
  inUnit : ∀ i, 0 ≤ point i ∧ point i < 1

namespace ThresholdLottery

noncomputable def eventMass (L : ThresholdLottery) (q : ℝ) : ℝ :=
  ∑ j, if L.point j < q then L.weight j else 0

def expectation (L : ThresholdLottery) (f : ℝ → ℝ) : ℝ :=
  ∑ j, L.weight j * f (L.point j)

private def atZero : ThresholdLottery :=
  ⟨1, fun _ => 1, fun _ => 0, fun _ => zero_le_one, by simp,
    fun _ => ⟨le_rfl, zero_lt_one⟩⟩

/-- A finite restriction of Lebesgue threshold probabilities, without using any
measure/integration import. The law works simultaneously for the whole finite
list, including the endpoints (note the strict threshold convention). -/
theorem exists_exact {I : Type*} (s : Finset I) (q : I → ℝ)
    (hq : ∀ i ∈ s, 0 ≤ q i ∧ q i ≤ 1) :
    ∃ L : ThresholdLottery, ∀ i ∈ s, L.eventMass (q i) = q i := by
  classical
  revert q
  refine Finset.strongInductionOn s ?_
  intro s ih q hq
  by_cases hs : s.Nonempty
  · obtain ⟨k, hk, hmax⟩ := s.exists_max_image q hs
    let m := q k
    have hm0 : 0 ≤ m := (hq k hk).1
    have hm1 : m ≤ 1 := (hq k hk).2
    by_cases hmz : m = 0
    · refine ⟨atZero, ?_⟩
      intro i hi
      have hqi : q i = 0 := le_antisymm ((hmax i hi).trans hmz.le) (hq i hi).1
      simp [eventMass, atZero, hqi]
    · have hm : 0 < m := lt_of_le_of_ne hm0 (Ne.symm hmz)
      obtain ⟨L, hL⟩ := ih (s.erase k) (Finset.erase_ssubset hk)
        (fun i => q i / m) (fun i hi =>
          ⟨div_nonneg (hq i (Finset.mem_of_mem_erase hi)).1 hm0,
            (div_le_one hm).mpr (hmax i (Finset.mem_of_mem_erase hi))⟩)
      let W : Fin (L.n + 1) → ℝ := Fin.cons (1 - m) (fun j => m * L.weight j)
      let T : Fin (L.n + 1) → ℝ :=
        Fin.cons (if m < 1 then m else 0) (fun j => m * L.point j)
      let M : ThresholdLottery :=
        ⟨L.n + 1, W, T, ?_, ?_, ?_⟩
      · refine ⟨M, ?_⟩
        intro i hi
        have hhead : (if T 0 < q i then W 0 else 0) = 0 := by
          by_cases hmLt : m < 1
          · have hn : ¬ m < q i := not_lt_of_ge (hmax i hi)
            simp [T, W, hmLt, hn]
          · have he : m = 1 := le_antisymm hm1 (le_of_not_gt hmLt)
            simp [T, W, he]
        have htail (j : Fin L.n) :
            (if T j.succ < q i then W j.succ else 0) =
              m * (if L.point j < q i / m then L.weight j else 0) := by
          have he : m * L.point j < q i ↔ L.point j < q i / m := by
            rw [mul_comm m, lt_div_iff₀ hm]
          by_cases h : L.point j < q i / m
          · simp [T, W, h, he.mpr h]
          · simp [T, W, h, (not_congr he).mpr h]
        change (∑ j, if T j < q i then W j else 0) = q i
        rw [Fin.sum_univ_succ, hhead, zero_add]
        simp_rw [htail]
        rw [← Finset.mul_sum]
        by_cases hik : i = k
        · subst i
          have ht (j : Fin L.n) : L.point j < q k / m := by
            change L.point j < m / m
            rw [div_self hmz]
            exact (L.inUnit j).2
          simp_rw [ite_eq_left (ht _)]
          rw [L.normalized, mul_one]
        · have hi' : i ∈ s.erase k := Finset.mem_erase.mpr ⟨hik, hi⟩
          have he := hL i hi'
          change (∑ j, if L.point j < q i / m then L.weight j else 0) = q i / m at he
          rw [he]
          field_simp [hmz]
      · intro j
        refine Fin.cases ?_ (fun i => ?_) j
        · simpa [W] using sub_nonneg.mpr hm1
        · simpa [W] using mul_nonneg hm0 (L.nonnegative i)
      · rw [Fin.sum_univ_succ]
        simp only [W, Fin.cons_zero, Fin.cons_succ]
        rw [← Finset.mul_sum, L.normalized, mul_one]
        ring
      · intro j
        refine Fin.cases ?_ (fun i => ?_) j
        · by_cases h : m < 1
          · simpa [T, h] using And.intro hm0 h
          · simp [T, h]
        · simp only [T, Fin.cons_succ]
          exact ⟨mul_nonneg hm0 (L.inUnit i).1,
            (mul_lt_mul_of_pos_left (L.inUnit i).2 hm).trans_le
              (by simpa only [mul_one] using hm1)⟩
  · exact ⟨atZero, fun i hi => (hs ⟨i, hi⟩).elim⟩

/-- Of finitely many sampled thresholds, one is no more expensive than its weighted mean. -/
theorem exists_le_expectation (L : ThresholdLottery) (f : ℝ → ℝ) :
    ∃ j : Fin L.n, f (L.point j) ≤ L.expectation f := by
  classical
  have hne : (Finset.univ : Finset (Fin L.n)).Nonempty := by
    by_contra h
    have he : (Finset.univ : Finset (Fin L.n)) = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    have hn := L.normalized
    rw [he, Finset.sum_empty] at hn
    exact zero_ne_one hn
  obtain ⟨j, _, hj⟩ := (Finset.univ : Finset (Fin L.n)).exists_min_image
    (fun i => f (L.point i)) hne
  refine ⟨j, ?_⟩
  calc
    f (L.point j) = (∑ i, L.weight i) * f (L.point j) := by
      rw [L.normalized, one_mul]
    _ = ∑ i, L.weight i * f (L.point j) := by rw [Finset.sum_mul]
    _ ≤ L.expectation f :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hj i hi) (L.nonnegative i)

end ThresholdLottery

@[expose] noncomputable def leftRound (t r : ℝ) : ℤ := ⌊r + t⌋
@[expose] noncomputable def rightRound (t r : ℝ) : ℤ := ⌈r - t⌉

/-- A common threshold preserves every integral cover constraint, even outside [0,1). -/
theorem round_cover (t f g : ℝ) (k : ℤ) (h : (k : ℝ) ≤ f + g) :
    k ≤ leftRound t f + rightRound t g := by
  unfold leftRound rightRound
  calc
    k ≤ ⌊(f + t) + (g - t)⌋ := Int.le_floor.mpr (by linarith)
    _ ≤ ⌊(f + t) + (⌈g - t⌉ : ℝ)⌋ :=
      Int.floor_mono (by linarith [Int.le_ceil (g - t)])
    _ = ⌊f + t⌋ + ⌈g - t⌉ := Int.floor_add_intCast _ _

theorem left_bounds (t r : ℝ) (W : ℤ) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hr0 : 0 ≤ r) (hrW : r ≤ (W : ℝ)) :
    0 ≤ leftRound t r ∧ leftRound t r ≤ W := by
  unfold leftRound
  constructor
  · apply Int.le_floor.mpr
    simpa using add_nonneg hr0 ht0
  · apply Int.lt_add_one_iff.mp
    apply Int.floor_lt.mpr
    push_cast
    linarith

theorem right_bounds (t r : ℝ) (W : ℤ) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hr0 : 0 ≤ r) (hrW : r ≤ (W : ℝ)) :
    0 ≤ rightRound t r ∧ rightRound t r ≤ W := by
  unfold rightRound
  exact ⟨Int.ceil_nonneg_of_neg_one_lt (by linarith), Int.ceil_le.mpr (by linarith)⟩

theorem left_as_step (t r : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (leftRound t r : ℝ) =
      (⌊r⌋ : ℝ) + 1 - (if t < 1 - Int.fract r then 1 else 0) := by
  unfold leftRound
  by_cases h : t < 1 - Int.fract r
  · have hb : ⌊r + t⌋ = ⌊r⌋ := by
      apply Int.floor_eq_iff.mpr
      rw [← Int.self_sub_floor] at h
      exact ⟨by linarith [Int.floor_le r], by linarith⟩
    simp [hb, h]
  · have hb : ⌊r + t⌋ = ⌊r⌋ + 1 := by
      apply Int.floor_eq_iff.mpr
      have hh := le_of_not_gt h
      rw [← Int.self_sub_floor] at hh
      constructor <;> push_cast <;> linarith [Int.lt_floor_add_one r]
    simp [hb, h]

theorem right_as_step (t r : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (rightRound t r : ℝ) = (⌊r⌋ : ℝ) + (if t < Int.fract r then 1 else 0) := by
  unfold rightRound
  by_cases h : t < Int.fract r
  · have hb : ⌈r - t⌉ = ⌊r⌋ + 1 := by
      apply Int.ceil_eq_iff.mpr
      rw [← Int.self_sub_floor] at h
      constructor <;> push_cast <;> linarith [Int.lt_floor_add_one r]
    simp [hb, h]
  · have hb : ⌈r - t⌉ = ⌊r⌋ := by
      apply Int.ceil_eq_iff.mpr
      have hh := le_of_not_gt h
      rw [← Int.self_sub_floor] at hh
      exact ⟨by linarith [Int.floor_le r], by linarith⟩
    simp [hb, h]


namespace ThresholdLottery

theorem expectation_const (L : ThresholdLottery) (r : ℝ) :
    L.expectation (fun _ => r) = r := by
  unfold expectation
  rw [← Finset.sum_mul, L.normalized, one_mul]

theorem expectation_add (L : ThresholdLottery) (f g : ℝ → ℝ) :
    L.expectation (fun t => f t + g t) = L.expectation f + L.expectation g := by
  simp only [expectation, mul_add, Finset.sum_add_distrib]

theorem expectation_sub (L : ThresholdLottery) (f g : ℝ → ℝ) :
    L.expectation (fun t => f t - g t) = L.expectation f - L.expectation g := by
  simp only [expectation, mul_sub, Finset.sum_sub_distrib]

theorem expectation_scale (L : ThresholdLottery) (a : ℝ) (f : ℝ → ℝ) :
    L.expectation (fun t => a * f t) = a * L.expectation f := by
  unfold expectation
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem expectation_sum (L : ThresholdLottery) {I : Type*} (s : Finset I)
    (f : I → ℝ → ℝ) :
    L.expectation (fun t => ∑ i ∈ s, f i t) = ∑ i ∈ s, L.expectation (f i) := by
  unfold expectation
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

theorem expectation_indicator (L : ThresholdLottery) (q : ℝ) :
    L.expectation (fun t => if t < q then 1 else 0) = L.eventMass q := by
  unfold expectation eventMass
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : L.point j < q <;> simp [h]

theorem expectation_leftRound (L : ThresholdLottery) (r : ℝ)
    (h : L.eventMass (1 - Int.fract r) = 1 - Int.fract r) :
    L.expectation (fun t => (leftRound t r : ℝ)) = r := by
  calc
    _ = L.expectation
        (fun t => (⌊r⌋ : ℝ) + 1 - (if t < 1 - Int.fract r then 1 else 0)) := by
      unfold expectation
      exact Finset.sum_congr rfl fun j _ =>
        congrArg (fun z : ℝ => L.weight j * z)
          (left_as_step _ _ (L.inUnit j).1 (L.inUnit j).2)
    _ = r := by
      rw [expectation_sub, expectation_const, expectation_indicator, h, ← Int.self_sub_floor]
      ring

theorem expectation_rightRound (L : ThresholdLottery) (r : ℝ)
    (h : L.eventMass (Int.fract r) = Int.fract r) :
    L.expectation (fun t => (rightRound t r : ℝ)) = r := by
  calc
    _ = L.expectation (fun t => (⌊r⌋ : ℝ) + (if t < Int.fract r then 1 else 0)) := by
      unfold expectation
      exact Finset.sum_congr rfl fun j _ =>
        congrArg (fun z : ℝ => L.weight j * z)
          (right_as_step _ _ (L.inUnit j).1 (L.inUnit j).2)
    _ = r := by
      rw [expectation_add, expectation_const, expectation_indicator, h, ← Int.self_sub_floor]
      ring

end ThresholdLottery

section FinitePrices

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Objective evaluated against arbitrary real lists of budgets. -/
@[expose] def priceCost (a : X → ℝ) (b : Y → ℝ) (f : X → ℝ) (g : Y → ℝ) : ℝ :=
  (∑ x, a x * f x) + ∑ y, b y * g y

/-- A single finite law of common thresholds leaves every coordinate expectation unchanged. -/
theorem exists_unbiased_lottery (f : X → ℝ) (g : Y → ℝ) :
    ∃ L : ThresholdLottery,
      (∀ x, L.expectation (fun t => (leftRound t (f x) : ℝ)) = f x) ∧
      (∀ y, L.expectation (fun t => (rightRound t (g y) : ℝ)) = g y) := by
  classical
  let q : X ⊕ Y → ℝ :=
    Sum.elim (fun x => 1 - Int.fract (f x)) (fun y => Int.fract (g y))
  have hq : ∀ i ∈ (Finset.univ : Finset (X ⊕ Y)), 0 ≤ q i ∧ q i ≤ 1 := by
    rintro (x | y) _
    · exact ⟨sub_nonneg.mpr (Int.fract_lt_one (f x)).le,
        sub_le_self _ (Int.fract_nonneg (f x))⟩
    · exact ⟨Int.fract_nonneg (g y), (Int.fract_lt_one (g y)).le⟩
  obtain ⟨L, hL⟩ := ThresholdLottery.exists_exact Finset.univ q hq
  exact ⟨L,
    fun x => L.expectation_leftRound (f x) (hL (Sum.inl x) (Finset.mem_univ _)),
    fun y => L.expectation_rightRound (g y) (hL (Sum.inr y) (Finset.mem_univ _))⟩

/-- There is a single common threshold that does not increase the price objective.
This statement does not assume signs for the budgets. -/
theorem exists_threshold_cost_le (a : X → ℝ) (b : Y → ℝ) (f : X → ℝ) (g : Y → ℝ) :
    ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧
      priceCost a b (fun x => (leftRound t (f x) : ℝ))
        (fun y => (rightRound t (g y) : ℝ)) ≤ priceCost a b f g := by
  obtain ⟨L, hf, hg⟩ := exists_unbiased_lottery f g
  let H : ℝ → ℝ := fun t => priceCost a b (fun x => (leftRound t (f x) : ℝ))
    (fun y => (rightRound t (g y) : ℝ))
  have hH : L.expectation H = priceCost a b f g := by
    unfold H priceCost
    rw [L.expectation_add, L.expectation_sum, L.expectation_sum]
    simp_rw [L.expectation_scale, hf, hg]
  obtain ⟨j, hj⟩ := L.exists_le_expectation H
  exact ⟨L.point j, (L.inUnit j).1, (L.inUnit j).2, hj.trans_eq hH⟩

/-- Synchronized integer rounding preserves all box and coverage constraints
and does not increase the weighted mean price. -/
theorem exists_bounded_integer_cover_le (a : X → ℝ) (b : Y → ℝ) (w : X → Y → ℤ)
    (W : ℤ) (f : X → ℝ) (g : Y → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ (W : ℝ)) (hg : ∀ y, 0 ≤ g y ∧ g y ≤ (W : ℝ))
    (hw : ∀ x y, (w x y : ℝ) ≤ f x + g y) :
    ∃ (p : X → ℤ) (q : Y → ℤ),
      (∀ x, 0 ≤ p x ∧ p x ≤ W) ∧ (∀ y, 0 ≤ q y ∧ q y ≤ W) ∧
      (∀ x y, w x y ≤ p x + q y) ∧
      priceCost a b (fun x => (p x : ℝ)) (fun y => (q y : ℝ)) ≤ priceCost a b f g := by
  obtain ⟨t, ht0, ht1, ht⟩ := exists_threshold_cost_le a b f g
  exact ⟨fun x => leftRound t (f x), fun y => rightRound t (g y),
    fun x => left_bounds t (f x) W ht0 ht1 (hf x).1 (hf x).2,
    fun y => right_bounds t (g y) W ht0 ht1 (hg y).1 (hg y).2,
    fun x y => round_cover t (f x) (g y) (w x y) (hw x y), ht⟩

end FinitePrices

end InvariantsUniversality.Transport.ThresholdRounding

#print axioms InvariantsUniversality.Transport.ThresholdRounding.ThresholdLottery.exists_exact
#print axioms InvariantsUniversality.Transport.ThresholdRounding.exists_unbiased_lottery
#print axioms InvariantsUniversality.Transport.ThresholdRounding.exists_bounded_integer_cover_le
