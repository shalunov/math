module

public import CapacityWeighted
import Mathlib.Algebra.Order.BigOperators.Group.Finset

public section
open scoped BigOperators Classical
open InvariantsUniversality.Transport.ThresholdRounding

namespace InvariantsUniversality.Transport.FiniteWeighted

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Exact optimal finite subplan and integer marginal prices on an arbitrary allowed support.
The score is bounded only on allowed pairs; no restriction is imposed off support. -/
theorem exists_weighted_supported_optimum (a : X → ℝ) (b : Y → ℝ)
    (E : X → Y → Prop) (w : X → Y → ℤ) (W : ℕ)
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ y, 0 ≤ b y)
    (hw : ∀ x y, E x y → 0 ≤ w x y ∧ w x y ≤ (W : ℤ)) :
    ∃ (p : X × Y → ℝ) (f : X → ℤ) (g : Y → ℤ),
      FiniteHall.IsSubplan a b E (fun x y => p (x, y)) ∧
      (∀ q : X × Y → ℝ, FiniteHall.IsSubplan a b E (fun x y => q (x, y)) →
        score w q ≤ score w p) ∧
      (∀ x, 0 ≤ f x ∧ f x ≤ (W : ℤ)) ∧ (∀ y, 0 ≤ g y ∧ g y ≤ (W : ℤ)) ∧
      (∀ x y, E x y → w x y ≤ f x + g y) ∧
      priceCost a b (fun x => (f x : ℝ)) (fun y => (g y : ℝ)) = score w p := by
  classical
  let w' : X → Y → ℤ := fun x y => if E x y then w x y else 0
  have hw' (x : X) (y : Y) : 0 ≤ w' x y ∧ w' x y ≤ (W : ℤ) := by
    by_cases h : E x y
    · simpa [w', h] using hw x y h
    · simp [w', h]
  obtain ⟨r, f, g, hr, hmax, hf, hg, hfg, hcost⟩ :=
    exists_weighted_subplan_optimum a b w' W ha hb hw'
  let p : X × Y → ℝ := fun z => if E z.1 z.2 then r z else 0
  have hle (x : X) (y : Y) : p (x, y) ≤ r (x, y) := by
    by_cases h : E x y <;> simp [p, h, hr.nonneg]
  have hp : FiniteHall.IsSubplan a b E (fun x y => p (x, y)) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x y
      by_cases h : E x y <;> simp [p, h, hr.nonneg]
    · intro x y h
      simp [p, h]
    · intro x
      exact (Finset.sum_le_sum fun y _ => hle x y).trans (hr.row_le x)
    · intro y
      exact (Finset.sum_le_sum fun x _ => hle x y).trans (hr.col_le y)
  have hscore : score w p = score w' r := by
    unfold score
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl fun y _ => ?_)
    by_cases h : E x y <;> simp [p, w', h]
  refine ⟨p, f, g, hp, ?_, hf, hg, fun x y h => ?_, hcost.trans hscore.symm⟩
  · intro q hq
    have hq' : IsSubcoupling a b q :=
      ⟨hq.nonneg, fun _ _ h => (h trivial).elim, hq.row_le, hq.col_le⟩
    have he : score w q = score w' q := by
      unfold score
      refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl fun y _ => ?_)
      by_cases h : E x y
      · simp [w', h]
      · simp [w', h, hq.off x y h]
    exact he.trans_le ((hmax q hq').trans_eq hscore.symm)
  · simpa [w', h] using hfg x y

end InvariantsUniversality.Transport.FiniteWeighted

#print axioms InvariantsUniversality.Transport.FiniteWeighted.exists_weighted_supported_optimum
