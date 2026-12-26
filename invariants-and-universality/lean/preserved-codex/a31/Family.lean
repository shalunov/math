import Composition
import Forward

open SimpleGraph

namespace CofiniteChain

/-- Require local finiteness so the natural-valued degree is meaningful. -/
def DegreeAtMost {V : Type*} (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∃ h : G.LocallyFinite, ∀ x, @SimpleGraph.degree V G x (h x) ≤ d

private def direction {n : ℕ} (x : ℕ × Fin (n + 1)) (y : (U n).neighborSet x) : Bool :=
  decide (x.2.val < y.val.2.val)

private lemma direction_injective {n : ℕ} (x : ℕ × Fin (n + 1)) :
    Function.Injective (direction x) := by
  rintro ⟨y, hy⟩ ⟨z, hz⟩ h
  change x.1 = y.1 ∧ (pathGraph (n + 1)).Adj x.2 y.2 at hy
  change x.1 = z.1 ∧ (pathGraph (n + 1)).Adj x.2 z.2 at hz
  refine Subtype.ext (Prod.ext (hy.1.symm.trans hz.1) (Fin.ext ?_))
  have h₁ := pathGraph_adj.mp hy.2
  have h₂ := pathGraph_adj.mp hz.2
  simp only [direction, decide_eq_decide] at h
  change (x.2.val < y.2.val ↔ x.2.val < z.2.val) at h
  change y.2.val = z.2.val
  omega

theorem degree_U (n : ℕ) : DegreeAtMost (U n) 2 := by
  let localFin : (U n).LocallyFinite :=
    fun x => Fintype.ofInjective _ (direction_injective x)
  refine ⟨localFin, fun x => ?_⟩
  rw [← card_neighborSet_eq_degree]
  simpa using Fintype.card_le_of_injective _ (direction_injective x)

theorem path_minor_U (n : ℕ) : Minor (pathGraph (n + 1)) (U n) :=
  Minor.of_injective (fun x => (0, x)) (fun _ _ h => congrArg Prod.snd h)
    (fun _ _ h => ⟨rfl, h⟩)

/-- Include initial segments in each copy in the forward construction.
A finite path in copy zero witnesses failure of the reverse inequality. -/
theorem U_minor_iff {m n : ℕ} : Minor (U m) (U n) ↔ m ≤ n := by
  constructor
  · intro h
    exact path_bound ((path_minor_U m).trans h)
  · intro h
    let e := Fin.castLE (Nat.succ_le_succ h)
    refine Minor.of_injective (fun x => (x.1, e x.2)) ?_ ?_
    · intro x y he
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
      exact Prod.ext h₁
        (Fin.castLE_injective (Nat.succ_le_succ h) h₂)
    · intro x y hxy
      have hadj := pathGraph_adj.mp hxy.2
      exact ⟨hxy.1, pathGraph_adj.mpr hadj⟩

end CofiniteChain
