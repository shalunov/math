import GraphChart
import LNEnumerate
import Mathlib.Data.Nat.Pairing

open Set MeasureTheory

namespace RNC

/-- Split the graph of each Lusin–Novikov enumerator into the fibers of the
least index that takes its value back to its argument. On one such fiber,
the enumerator at that fixed reverse index is a measurable inverse. -/
theorem borel_charts {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    (R : X → X → Prop) (hR : Equivalence R)
    (hb : MeasurableSet {p : X × X | R p.1 p.2})
    (hc : ∀ x, {y | R x y}.Countable) :
    ∃ c : ℕ → Chart X,
      (∀ n x, x ∈ (c n).s → R x ((c n).f x)) ∧
      (∀ x y, R x y → ∃ n, x ∈ (c n).s ∧ (c n).f x = y) := by
  classical
  obtain ⟨e, he, hen⟩ := LusinNovikov.exists_total_borel_enumerator
    (P := {p : X × X | R p.1 p.2}) hb hc (fun x => ⟨x, hR.refl x⟩)
  have hf (i : ℕ) (x : X) : R x (e i x) := (hen x _).mpr ⟨i, rfl⟩
  have hex (i : ℕ) (x : X) : ∃ j, e j (e i x) = x :=
    (hen _ x).mp (hR.symm (hf i x))
  let k (i : ℕ) (x : X) : ℕ := Nat.find (hex i x)
  have hk (i : ℕ) : Measurable (k i) :=
    measurable_find (hex i) fun j => measurableSet_eq_fun ((he j).comp (he i)) measurable_id
  let part (i j : ℕ) : Chart X :=
    { f := e i
      g := e j
      s := k i ⁻¹' {j}
      hf := he i
      hg := he j
      hs := hk i (measurableSet_singleton j)
      inv := by
        intro x hx
        rw [← show k i x = j from hx]
        exact Nat.find_spec (hex i x) }
  refine ⟨fun n => part (Nat.unpair n).1 (Nat.unpair n).2, fun n x _ => hf _ x, ?_⟩
  intro x y hxy
  obtain ⟨i, hi⟩ := (hen x y).mp hxy
  refine ⟨Nat.pair i (k i x), ?_⟩
  simp only [Nat.unpair_pair]
  exact ⟨rfl, hi⟩

end RNC
