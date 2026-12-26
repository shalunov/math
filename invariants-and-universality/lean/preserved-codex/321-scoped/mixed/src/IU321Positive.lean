import IU321Shape

/-! Adapting the printed positive-arity convention of §3.1.1 to arbitrary
finite tuples. The ordinal clause itself remains an independent input. -/

open Function

namespace IU321

universe u w

/-- The ordinal clause restricted to positive arities, both in the roster
and in the guarantee of shape preservation. -/
def PositiveOrdinalCopy : Prop :=
  ∀ {J : Type u} [Countable J] (k : J → ℕ)
    (g : ∀ j, (Fin (k j) ↪ X) → Ordinal.{w}), (∀ j, 0 < k j) →
    (∀ j, OrdinalBorel (g j)) →
    ∃ e : Xh ↪ X, BorelLift e ∧
      (∀ (m : ℕ), 0 < m → ∀ s : Fin m → Xh, shape (forgetX ∘ e ∘ s) = shape s) ∧
      ∀ (j : J) (x y : Fin (k j) ↪ Xh), shape x = shape y →
        g j (x.trans e) = g j (y.trans e)

/-- Apply the positive clause once to the positive subfamily, even when
that subfamily is empty. There is only one tuple at arity zero. -/
theorem ordinalCopy_of_positive (h : PositiveOrdinalCopy.{u,w}) : OrdinalCopy.{u,w} := by
  intro J _ k g hg
  obtain ⟨e, hL, hS, he⟩ := h (fun j : {j : J // 0 < k j} => k j.1)
    (fun j => g j.1) (fun j => j.2) (fun j => hg j.1)
  refine ⟨e, hL, ?_, ?_⟩
  · intro m s
    by_cases hm : 0 < m
    · exact hS m hm s
    · exact congrArg shape (funext fun i => (hm (Nat.zero_lt_of_lt i.isLt)).elim)
  · intro j x y hxy
    by_cases hj : 0 < k j
    · exact he ⟨j, hj⟩ x y hxy
    · have hEq : x = y := Embedding.ext fun i => (hj (Nat.zero_lt_of_lt i.isLt)).elim
      rw [hEq]

/-- Transfer shape preservation to any finite type of positions, in
particular a disjoint sum of positions of different arities. -/
theorem PreservesShapes.on_finite {e : Xh ↪ X} (h : PreservesShapes e)
    {α : Type*} [Finite α] (s : α → Xh) : shape (forgetX ∘ e ∘ s) = shape s := by
  obtain ⟨m, ⟨a⟩⟩ := Finite.exists_equiv_fin α
  exact (shape_pullback_iff a.symm.surjective _ _).mp (h m (s ∘ a.symm))

end IU321
