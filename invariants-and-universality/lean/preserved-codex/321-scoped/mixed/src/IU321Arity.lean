import IU321Mixed

/-! Packaging the ordinal roster in the universe and arity order of the
independent copy theorem. This file does not declare any foreign constants. -/

open Set Function

namespace IU321

universe u v w

/-- Ordinal consequences needed from a copy theorem with its indices
organized by arity. The two arguments for lists can use an empty family. -/
def ArityOrdinalCopy : Prop :=
  ∀ {J : ℕ → Type} [∀ m, Countable (J m)]
    (O : ∀ m, J m → (Fin m ↪ X) → Ordinal.{w}), (∀ m j, OrdinalBorel (O m j)) →
    ∃ e : Xh ↪ X, BorelLift e ∧ PreservesShapes e ∧
      ∀ (m : ℕ) (j : J m) (x y : Fin m ↪ Xh), shape x = shape y →
        O m j (x.trans e) = O m j (y.trans e)

variable {T : Type u} [Countable T] (k : T → ℕ)
    (g : ∀ t, (Fin (k t) ↪ X) → Ordinal.{w})

/-- Shrinking is only applied to the countable index type. Both the
actual domain and the answer maps remain unchanged. -/
abbrev AtArity (m : ℕ) : Type := Shrink.{0} {t : T // k t = m}

theorem atArity_countable (m : ℕ) : Countable (AtArity k m) :=
  Countable.of_equiv _ (equivShrink.{0} {t : T // k t = m})

noncomputable def atArityEquiv (m : ℕ) : {t : T // k t = m} ≃ AtArity k m :=
  equivShrink.{0} _

noncomputable def transportMap (m : ℕ) (p : {t : T // k t = m}) :
    (Fin m ↪ X) → Ordinal.{w} :=
  p.2 ▸ g p.1

noncomputable def byArity (m : ℕ) (a : AtArity k m) : (Fin m ↪ X) → Ordinal.{w} :=
  transportMap k g m ((atArityEquiv k m).symm a)

theorem byArity_original (t : T) :
    byArity k g (k t) (atArityEquiv k (k t) ⟨t, rfl⟩) = g t := by
  rw [byArity, Equiv.symm_apply_apply]
  rfl

theorem byArity_borel (hg : ∀ t, OrdinalBorel (g t)) (m : ℕ) (a : AtArity k m) :
    OrdinalBorel (byArity k g m a) := by
  obtain ⟨⟨t, ht⟩, rfl⟩ := (atArityEquiv k m).surjective a
  subst m
  rw [byArity_original]
  exact hg t

theorem ordinalCopy_of_arity (h : ArityOrdinalCopy.{w}) : OrdinalCopy.{u,w} := by
  intro T _ k g hg
  let _ : ∀ m, Countable (AtArity k m) := atArity_countable k
  obtain ⟨e, hL, hS, he⟩ := h (byArity k g) (byArity_borel k g hg)
  refine ⟨e, hL, hS, fun t x y hxy => ?_⟩
  rw [← byArity_original k g t]
  exact he _ _ x y hxy

variable {I : Type u} [Countable I] {Y : Type v} (n : I → ℕ)
  (f : ∀ i, (Fin (n i) ↪ X) → Y)

/-- Concrete family for an arity-indexed producer. The last conjunct is
the application to its one output embedding, even when other maps were
submitted simultaneously. The indices are small for arbitrary countable I. -/
theorem arity_roster (hf : MixedBorel n f) :
    ∃ (J : ℕ → Type) (O : ∀ m, J m → (Fin m ↪ X) → Ordinal.{w}),
      (∀ m, Countable (J m)) ∧ (∀ m j, OrdinalBorel (O m j)) ∧
      (∀ m j x, O m j x = 0 ∨ O m j x = 1) ∧
      ∀ e : Xh ↪ X, (∀ m j (x y : Fin m ↪ Xh), shape x = shape y →
        O m j (x.trans e) = O m j (y.trans e)) → MixedOn n f e := by
  let ar : Roster n → ℕ := fun r => r.2.2.k
  let g : ∀ r, (Fin (ar r) ↪ X) → Ordinal.{w} := probe n f
  refine ⟨AtArity ar, byArity ar g, atArity_countable ar,
    byArity_borel ar g (probe_borel n f hf), ?_, ?_⟩
  · intro m a
    obtain ⟨⟨r, hr⟩, rfl⟩ := (atArityEquiv ar m).surjective a
    subst m
    rw [byArity_original]
    intro x
    unfold g probe bit
    split <;> simp
  · intro e he
    apply mixed_on_same_copy.{u,v,w} n f e
    intro r x y hxy
    change g r (x.trans e) = g r (y.trans e)
    rw [← byArity_original ar g r]
    exact he _ _ x y hxy

end IU321
