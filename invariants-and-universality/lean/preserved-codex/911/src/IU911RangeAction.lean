import IU911Perm
import Mathlib.Basic.Denumerable
import Mathlib.Data.Nat.Pairing

/-! InvariantChoice.tex, line 1997. Equality of countable ranges reduces to
a full symmetric-group orbit by repeating each coordinate infinitely often. -/

namespace InvariantsUniversality.OrbitCompact

open Set Function
open scoped Permutations

namespace RangeAction

/-- The left action of the full symmetric group by reindexing. -/
scoped instance reindex : MulAction (Equiv.Perm ℕ) (ℕ → ℝ) where
  smul g a := a ∘ g.symm
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem continuous_reindex : Continuous (fun p : Equiv.Perm ℕ × (ℕ → ℝ) => p.1 • p.2) := by
  have eval : Continuous (fun q : (ℕ → ℝ) × ℕ => q.1 q.2) :=
    continuous_prod_of_discrete_right.mpr continuous_apply
  exact continuous_pi fun n => eval.comp (continuous_snd.prodMk
    (((continuous_apply n).comp Permutations.backward).comp continuous_fst))

/-- Each old index i appears at every position pair(i,k). -/
def expand (a : ℕ → ℝ) (n : ℕ) : ℝ := a (Nat.unpair n).1

theorem continuous_expand : Continuous expand :=
  continuous_pi fun n => continuous_apply (Nat.unpair n).1

theorem range_expand (a : ℕ → ℝ) : range (expand a) = range a := by
  have surj : Surjective (fun n => (Nat.unpair n).1) := fun i =>
    ⟨Nat.pair i 0, by simp only [Nat.unpair_pair]⟩
  exact surj.range_comp a

theorem infinite_fiber {a : ℕ → ℝ} {r : ℝ} (hr : r ∈ range a) :
    Infinite {n // expand a n = r} := by
  obtain ⟨i, rfl⟩ := hr
  let j (k : ℕ) : {n // expand a n = a i} := ⟨Nat.pair i k, by simp [expand]⟩
  exact Infinite.of_injective j fun _ _ h => (Nat.pair_eq_pair.mp (congrArg Subtype.val h)).2

/-- All expanded fibers of the same value have matching cardinalities,
including the empty fibers outside the common range. -/
theorem match_fibers {a b : ℕ → ℝ} (h : range a = range b) (r : ℝ) :
    Nonempty ({n // expand a n = r} ≃ {n // expand b n = r}) := by
  by_cases hr : r ∈ range a
  · have := infinite_fiber hr
    have := infinite_fiber (show r ∈ range b from h ▸ hr)
    exact nonempty_equiv_of_countable
  · have ha : IsEmpty {n // expand a n = r} :=
      ⟨fun n => hr ⟨(Nat.unpair n.val).1, n.property⟩⟩
    have hb : IsEmpty {n // expand b n = r} :=
      ⟨fun n => hr (h.symm ▸ (show r ∈ range b from ⟨(Nat.unpair n.val).1, n.property⟩))⟩
    exact ⟨Equiv.equivOfIsEmpty _ _⟩

theorem range_iff (a b : ℕ → ℝ) :
    range a = range b ↔ ∃ g : Equiv.Perm ℕ, g • expand a = expand b := by
  constructor
  · intro h
    let e := fun r => (match_fibers h.symm r).some
    exact ⟨(Equiv.ofFiberEquiv e).symm, funext (Equiv.ofFiberEquiv_map e)⟩
  · rintro ⟨g, hg⟩
    change expand a ∘ g.symm = expand b at hg
    rw [← range_expand a, ← range_expand b, ← hg, g.symm.surjective.range_comp]

end RangeAction

open scoped RangeAction

/-- A Borel reduction to equality of countable sets of reals yields a Borel
reduction to an orbit of a jointly Borel action of the full symmetric group. -/
theorem range_classifiable {X : Type*} [MeasurableSpace X] (E : X → X → Prop)
    (θ : X → ℕ → ℝ) (hθ : Measurable θ)
    (red : ∀ x y, E x y ↔ range (θ x) = range (θ y)) :
    ∃ (Z : Type) (_ : MeasurableSpace Z) (_ : StandardBorelSpace Z)
      (_ : MulAction (Equiv.Perm ℕ) Z) (f : X → Z),
      Measurable (fun p : Equiv.Perm ℕ × Z => p.1 • p.2) ∧ Measurable f ∧
      ∀ x y, E x y ↔ ∃ g : Equiv.Perm ℕ, g • f x = f y := by
  exact ⟨ℕ → ℝ, inferInstance, inferInstance, RangeAction.reindex, RangeAction.expand ∘ θ,
    RangeAction.continuous_reindex.measurable, RangeAction.continuous_expand.measurable.comp hθ,
    fun x y => (red x y).trans (RangeAction.range_iff _ _)⟩

end InvariantsUniversality.OrbitCompact
