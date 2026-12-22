module

public import FiniteWeighted
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

public section
open scoped BigOperators Classical
open InvariantsUniversality.Transport.ThresholdRounding

namespace InvariantsUniversality.Transport.FiniteWeighted

variable {X Y : Type*} [Fintype X] [Fintype Y]

abbrev IsSubcoupling (a : X → ℝ) (b : Y → ℝ) (p : X × Y → ℝ) : Prop :=
  FiniteHall.IsSubplan a b (fun _ _ => True) (fun x y => p (x, y))

theorem subscore_le_price {a : X → ℝ} {b : Y → ℝ} {w : X → Y → ℤ} {p : X × Y → ℝ}
    (hp : IsSubcoupling a b p) {f : X → ℝ} {g : Y → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ y, 0 ≤ g y)
    (h : ∀ x y, (w x y : ℝ) ≤ f x + g y) : score w p ≤ priceCost a b f g := by
  calc
    _ ≤ ∑ x, ∑ y, p (x, y) * (f x + g y) :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left (h x y) (hp.nonneg x y)
    _ = ((∑ x, (∑ y, p (x, y)) * f x) + ∑ y, (∑ x, p (x, y)) * g y) := by
      simp only [mul_add, Finset.sum_add_distrib]
      congr 1
      · simp_rw [Finset.sum_mul]
      · rw [Finset.sum_comm]
        simp_rw [Finset.sum_mul]
    _ ≤ priceCost a b f g := add_le_add
      (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hp.row_le x) (hf x))
      (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hp.col_le y) (hg y))

/-- Exact finite weighted subplans for arbitrary nonnegative real budgets,
including unequal totals, empty sides, and total budget zero. -/
theorem exists_weighted_subplan_optimum (a : X → ℝ) (b : Y → ℝ) (w : X → Y → ℤ) (W : ℕ)
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ y, 0 ≤ b y)
    (hw : ∀ x y, 0 ≤ w x y ∧ w x y ≤ (W : ℤ)) :
    ∃ (p : X × Y → ℝ) (f : X → ℤ) (g : Y → ℤ),
      IsSubcoupling a b p ∧ (∀ q, IsSubcoupling a b q → score w q ≤ score w p) ∧
      (∀ x, 0 ≤ f x ∧ f x ≤ (W : ℤ)) ∧ (∀ y, 0 ≤ g y ∧ g y ≤ (W : ℤ)) ∧
      (∀ x y, w x y ≤ f x + g y) ∧
      priceCost a b (fun x => (f x : ℝ)) (fun y => (g y : ℝ)) = score w p := by
  classical
  let A := ∑ x, a x
  let B := ∑ y, b y
  let T := A + B
  have hA : 0 ≤ A := Finset.sum_nonneg (fun x _ => ha x)
  have hB : 0 ≤ B := Finset.sum_nonneg (fun y _ => hb y)
  by_cases ht0 : T = 0
  · have hAz : A = 0 := by dsimp [T] at ht0; linarith
    have hBz : B = 0 := by dsimp [T] at ht0; linarith
    have hax (x : X) : a x = 0 := le_antisymm
      ((Finset.single_le_sum (fun u _ => ha u) (Finset.mem_univ x)).trans_eq hAz) (ha x)
    have hby (y : Y) : b y = 0 := le_antisymm
      ((Finset.single_le_sum (fun v _ => hb v) (Finset.mem_univ y)).trans_eq hBz) (hb y)
    let p : X × Y → ℝ := 0
    let f : X → ℤ := fun _ => W
    let g : Y → ℤ := 0
    have hp : IsSubcoupling a b p :=
      ⟨fun _ _ => le_rfl, fun _ _ _ => rfl,
        fun x => by simpa [p] using ha x, fun y => by simpa [p] using hb y⟩
    have hf (x : X) : 0 ≤ f x ∧ f x ≤ (W : ℤ) := ⟨Int.natCast_nonneg _, le_rfl⟩
    have hg (y : Y) : 0 ≤ g y ∧ g y ≤ (W : ℤ) := ⟨le_rfl, Int.natCast_nonneg _⟩
    have hfg (x : X) (y : Y) : w x y ≤ f x + g y := by simpa [f, g] using (hw x y).2
    have hr : priceCost a b (fun x => (f x : ℝ)) (fun y => (g y : ℝ)) = score w p := by
      simp [priceCost, score, p, hax, hby]
    refine ⟨p, f, g, hp, ?_, hf, hg, hfg, hr⟩
    intro q hq
    exact (subscore_le_price hq (fun x => by exact_mod_cast (hf x).1)
      (fun y => by exact_mod_cast (hg y).1) (fun x y => by exact_mod_cast hfg x y)).trans_eq hr
  · have ht : 0 < T := lt_of_le_of_ne (add_nonneg hA hB) (Ne.symm ht0)
    let a' : Option X → ℝ
      | none => B / T
      | some x => a x / T
    let b' : Option Y → ℝ
      | none => A / T
      | some y => b y / T
    let w' : Option X → Option Y → ℤ
      | some x, some y => w x y
      | _, _ => 0
    have ha' (x : Option X) : 0 ≤ a' x := by
      cases x with
      | none => exact div_nonneg hB ht.le
      | some x => exact div_nonneg (ha x) ht.le
    have hb' (y : Option Y) : 0 ≤ b' y := by
      cases y with
      | none => exact div_nonneg hA ht.le
      | some y => exact div_nonneg (hb y) ht.le
    have hW : 0 ≤ (W : ℤ) := Int.natCast_nonneg _
    have hw' (x : Option X) (y : Option Y) : 0 ≤ w' x y ∧ w' x y ≤ (W : ℤ) := by
      cases x <;> cases y <;> simp [w', hW, hw]
    have ha1 : ∑ x, a' x = 1 := by
      rw [Fintype.sum_option]
      change B / T + ∑ x, a x / T = 1
      simp only [div_eq_mul_inv, ← Finset.sum_mul]
      change B * T⁻¹ + A * T⁻¹ = 1
      field_simp [ht0]
      dsimp [T]
      ring
    have hb1 : ∑ y, b' y = 1 := by
      rw [Fintype.sum_option]
      change A / T + ∑ y, b y / T = 1
      simp only [div_eq_mul_inv, ← Finset.sum_mul]
      change A * T⁻¹ + B * T⁻¹ = 1
      field_simp [ht0]
      rfl
    obtain ⟨q, F, G, hq, _, hF, hG, hFG, hcost⟩ :=
      exists_weighted_optimum a' b' w' W ha' hb' ha1 hb1 hw'
    let p : X × Y → ℝ := fun z => T * q (.some z.1, .some z.2)
    let f : X → ℤ := fun x => F (.some x)
    let g : Y → ℤ := fun y => G (.some y)
    have hf (x : X) : 0 ≤ f x ∧ f x ≤ (W : ℤ) := hF _
    have hg (y : Y) : 0 ≤ g y ∧ g y ≤ (W : ℤ) := hG _
    have hfg (x : X) (y : Y) : w x y ≤ f x + g y := hFG _ _
    have hscalar (u : ℝ) : T * (u / T) = u := by field_simp [ht0]
    have hp : IsSubcoupling a b p := by
      refine ⟨fun x y => mul_nonneg ht.le (hq.nonneg _ _), fun _ _ h => (h trivial).elim, ?_, ?_⟩
      · intro x
        have hr := hq.row_eq (some x)
        rw [Fintype.sum_option] at hr
        have hle : (∑ y, q (some x, some y)) ≤ a x / T := by
          change q (some x, none) + (∑ y, q (some x, some y)) = a x / T at hr
          linarith [hq.nonneg (some x) none]
        change (∑ y, T * q (some x, some y)) ≤ a x
        rw [← Finset.mul_sum, ← hscalar (a x)]
        exact mul_le_mul_of_nonneg_left hle ht.le
      · intro y
        have hc := hq.col_eq (some y)
        rw [Fintype.sum_option] at hc
        have hle : (∑ x, q (some x, some y)) ≤ b y / T := by
          change q (none, some y) + (∑ x, q (some x, some y)) = b y / T at hc
          linarith [hq.nonneg none (some y)]
        change (∑ x, T * q (some x, some y)) ≤ b y
        rw [← Finset.mul_sum, ← hscalar (b y)]
        exact mul_le_mul_of_nonneg_left hle ht.le
    have hqscore : score w' q = ∑ x, ∑ y, q (some x, some y) * (w x y : ℝ) := by
      unfold score
      rw [Fintype.sum_option]
      simp [w', Fintype.sum_option]
    have hscore : score w p = T * score w' q := by
      rw [hqscore]
      simp only [score, p, Finset.mul_sum, mul_assoc]
    have hfee : T * priceCost a' b' (fun i => (F i : ℝ)) (fun j => (G j : ℝ)) =
        B * (F none : ℝ) + A * (G none : ℝ) +
          priceCost a b (fun x => (f x : ℝ)) (fun y => (g y : ℝ)) := by
      unfold priceCost
      rw [Fintype.sum_option, Fintype.sum_option]
      change T * (B / T * (F none : ℝ) + ∑ x, a x / T * (f x : ℝ) +
        (A / T * (G none : ℝ) + ∑ y, b y / T * (g y : ℝ))) = _
      simp only [mul_add, Finset.mul_sum, ← mul_assoc, hscalar]
      ring
    have hdummy : 0 ≤ B * (F none : ℝ) + A * (G none : ℝ) :=
      add_nonneg (mul_nonneg hB (by exact_mod_cast (hF none).1))
        (mul_nonneg hA (by exact_mod_cast (hG none).1))
    have hprice : priceCost a b (fun x => (f x : ℝ)) (fun y => (g y : ℝ)) ≤ score w p := by
      rw [hcost, ← hscore] at hfee
      linarith
    have hBnd (z : X × Y → ℝ) (hz : IsSubcoupling a b z) :
        score w z ≤ priceCost a b (fun x => (f x : ℝ)) (fun y => (g y : ℝ)) :=
      subscore_le_price hz (fun x => by exact_mod_cast (hf x).1)
        (fun y => by exact_mod_cast (hg y).1) (fun x y => by exact_mod_cast hfg x y)
    exact ⟨p, f, g, hp, fun z hz => (hBnd z hz).trans hprice, hf, hg, hfg,
      le_antisymm hprice (hBnd p hp)⟩

end InvariantsUniversality.Transport.FiniteWeighted

#print axioms InvariantsUniversality.Transport.FiniteWeighted.exists_weighted_subplan_optimum
