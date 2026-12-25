import Framework
import Mathlib.Data.Set.Finite.Basic

/-! The finite box argument of `ind:thm:class`
(Independent-Classes.tex, lines 68–74 and 92–99). -/

namespace IU.Ch5

/-- Iterate separation on the finitely many occupied blocks. The parameter
`Good` may express Borel dependence on the input or agreement of formula
values for a pair of inputs. A tuple tagged `none` belongs to the remainder. -/
theorem Theory.boxes {M I : Type} (T : Theory M I)
    {J Ω : Type} (label : J → I) (c : Ω → J → M)
    (hc : ∀ ω j, T.tag (c ω j) = some (label j))
    (Good : (Ω → Prop) → Prop)
    (hand : ∀ p q, Good p → Good q → Good (fun ω => p ω ∧ q ω))
    (hor : ∀ (n : ℕ) (p : Fin n → Ω → Prop), (∀ k, Good (p k)) → Good (fun ω => ∃ k, p k ω))
    {α : Type} [Finite α] (P : (α → M) → Prop) (hp : P ∈ T.D α)
    (x : Ω → α → M) (t : α → Option J)
    (ht : ∀ ω a j, T.E (x ω a) (c ω j) ↔ t a = some j)
    (known : ∀ {β : Type} [Finite β] (Q : (β → M) → Prop), Q ∈ T.D β →
      ∀ (f : β → α) (j : Option J), (∀ a, t (f a) = j) → Good (fun ω => Q (x ω ∘ f))) :
    Good (fun ω => P (x ω)) := by
  classical
  have aux (s : Finset J) : ∀ {β : Type} [Finite β] (Q : (β → M) → Prop), Q ∈ T.D β →
      ∀ (f : β → α), (∀ a j, t (f a) = some j → j ∈ s) → Good (fun ω => Q (x ω ∘ f)) := by
    induction s using Finset.induction_on with
    | empty =>
      intro β _ Q hQ f hf
      apply known Q hQ f none
      intro a
      cases h : t (f a) with
      | none => rfl
      | some j => exact False.elim (Finset.notMem_empty j (hf a j h))
    | @insert j s _ ih =>
      intro β _ Q hQ f hf
      let b : Set β := {a | t (f a) = some j}
      obtain ⟨n, L, R, hL, hR, split⟩ := T.split hQ b (label j)
      have box (ω : Ω) := split (x ω ∘ f) (c ω j) (hc ω j) (fun a => ht ω (f a) j)
      rw [show (fun ω => Q (x ω ∘ f)) = _ from funext fun ω => propext (box ω)]
      apply hor n
      intro k
      apply hand
      · exact known (L k) (hL k) (fun a => f a.val) (some j) (fun a => a.property)
      · apply ih (R k) (hR k) (fun a => f a.val)
        intro a l hl
        exact (Finset.mem_insert.mp (hf a.val l hl)).resolve_left fun e =>
          a.property (hl.trans (congrArg some e))
  have finiteTags : (some ⁻¹' Set.range t).Finite :=
    (Set.finite_range t).preimage (Option.some_injective J).injOn
  exact aux finiteTags.toFinset P hp id (fun a _ h =>
    finiteTags.mem_toFinset.mpr ⟨a, h⟩)

end IU.Ch5

#print axioms IU.Ch5.Theory.boxes
