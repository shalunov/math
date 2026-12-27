import Names
import Mathlib.Order.FixedPoints
import Mathlib.SetTheory.Ordinal.Basic

/-!
# A Boolean-valued bijection with a full powerset

The count of names gives a surjection, but repeated names need not have
bottom equality. We disjointify an enumeration in a ground well-order
and apply the least fixed point construction of Cantor–Bernstein. The
result is an actual family with pairwise bottom equality and full local
coverage of every name.
-/

namespace FixedCardinal

universe u v w
variable {I : Type w} {X : Type v} {B : Type u} [CompleteBooleanAlgebra B]

def FullBijection (f : I → X → B) : Prop :=
  (∀ i j, i ≠ j → eqVal (f i) (f j) = ⊥) ∧
  (∀ s : X → B, (⨆ i, eqVal (f i) s) = ⊤)

namespace BV

variable {p q r : B} {s t z : X → B}

theorem split (a : B) (h : p ⊓ a ≤ q) (g : p ⊓ aᶜ ≤ q) : p ≤ q := by
  exact (sup_inf_inf_compl (x := p) (y := a)).ge.trans (sup_le h g)

theorem eq_iff : p ≤ eqVal s t ↔ ∀ x, p ⊓ s x = p ⊓ t x := by
  simp only [eqVal, le_iInf_iff, le_inf_iff, le_himp_iff]
  refine forall_congr' fun x => ?_
  exact ⟨fun h => le_antisymm (le_inf inf_le_left h.1) (le_inf inf_le_left h.2),
    fun h => ⟨h.le.trans inf_le_right, h.ge.trans inf_le_right⟩⟩

theorem sym (h : p ≤ eqVal s t) : p ≤ eqVal t s :=
  eq_iff.mpr fun x => (eq_iff.mp h x).symm

theorem trans (h : p ≤ eqVal s t) (g : p ≤ eqVal t z) : p ≤ eqVal s z :=
  eq_iff.mpr fun x => (eq_iff.mp h x).trans (eq_iff.mp g x)

def mix (p : B) (s t : X → B) : X → B := fun x => p ⊓ s x ⊔ pᶜ ⊓ t x

theorem left : p ≤ eqVal (mix p s t) s := by
  apply eq_iff.mpr
  intro x
  simp [mix, inf_sup_left, ← inf_assoc]

theorem right : pᶜ ≤ eqVal (mix p s t) t := by
  apply eq_iff.mpr
  intro x
  simp [mix, inf_sup_left, ← inf_assoc]

variable (e a : I → X → B)

/-- The Boolean region where the indexed name has already occurred. -/
noncomputable def repeatVal (i : I) : B :=
  ⨆ j, ⨆ _ : WellOrderingRel j i, eqVal (e j) (e i)

theorem least_covers (he : Function.Surjective e) (s : X → B) :
    (⨆ i, (repeatVal e i)ᶜ ⊓ eqVal (e i) s) = ⊤ := by
  let c := ⨆ i, (repeatVal e i)ᶜ ⊓ eqVal (e i) s
  have H (i : I) : eqVal (e i) s ≤ c := by
    induction i using (IsWellOrder.wf (r := WellOrderingRel)).induction with
    | h i ih =>
      apply split (repeatVal e i)
      · unfold repeatVal
        simp only [inf_iSup_eq, iSup_le_iff]
        intro j hj
        exact (trans inf_le_right inf_le_left).trans (ih j hj)
      · rw [inf_comm]
        exact le_iSup (fun j => (repeatVal e j)ᶜ ⊓ eqVal (e j) s) i
  obtain ⟨i, hi⟩ := he s
  have hi' := H i
  rw [hi, eqVal_self] at hi'
  exact top_unique hi'

noncomputable def step : (I → B) →o (I → B) where
  toFun u i := repeatVal e i ⊔ ⨆ j, u j ⊓ eqVal (a j) (e i)
  monotone' := fun _ _ h _ => sup_le_sup le_rfl
    (iSup_mono fun j => inf_le_inf_right _ (h j))

variable {e a}

theorem bijection (he : Function.Surjective e)
    (ha : ∀ i j, i ≠ j → eqVal (a i) (a j) = ⊥) :
    ∃ f : I → X → B, FullBijection f := by
  let u := OrderHom.lfp (step e a)
  have hu (i : I) : repeatVal e i ⊔ (⨆ j, u j ⊓ eqVal (a j) (e i)) = u i :=
    congrFun (OrderHom.map_lfp (step e a)) i
  let f (i : I) := mix (u i) (a i) (e i)
  have hl (i : I) : u i ≤ eqVal (f i) (a i) := left
  have hr (i : I) : (u i)ᶜ ≤ eqVal (f i) (e i) := right
  have cross (i j : I) {b : B} (h : b ≤ u i) (g : b ≤ (u j)ᶜ)
      (k : b ≤ eqVal (f i) (f j)) : b ≤ ⊥ := by
    have heq := trans (sym (h.trans (hl i))) (trans k (g.trans (hr j)))
    have hj : b ≤ u j := (le_sup_of_le_right (le_iSup_of_le i (le_inf h heq))).trans (hu j).le
    exact (le_inf hj g).trans inf_compl_eq_bot.le
  have old (i j : I) (hij : WellOrderingRel i j) {b : B} (h : b ≤ (u i)ᶜ)
      (g : b ≤ (u j)ᶜ) (k : b ≤ eqVal (f i) (f j)) : b ≤ ⊥ := by
    have heq := trans (sym (h.trans (hr i))) (trans k (g.trans (hr j)))
    have hrep : b ≤ repeatVal e j := le_iSup_of_le i (le_iSup_of_le hij heq)
    have hj : b ≤ u j := (le_sup_of_le_left hrep).trans (hu j).le
    exact (le_inf hj g).trans inf_compl_eq_bot.le
  refine ⟨f, ?_, ?_⟩
  · intro i j hij
    apply eq_bot_iff.mpr
    apply split (u i) <;> apply split (u j)
    · exact (trans (sym ((inf_le_left.trans inf_le_right).trans (hl i)))
        (trans (inf_le_left.trans inf_le_left) (inf_le_right.trans (hl j)))).trans
          (ha i j hij).le
    · exact cross i j (inf_le_left.trans inf_le_right) inf_le_right (inf_le_left.trans inf_le_left)
    · exact cross j i inf_le_right (inf_le_left.trans inf_le_right)
        (sym (inf_le_left.trans inf_le_left))
    · rcases trichotomous (r := WellOrderingRel) i j with h|h|h
      · exact old i j h (inf_le_left.trans inf_le_right) inf_le_right (inf_le_left.trans inf_le_left)
      · exact (hij h).elim
      · exact old j i h inf_le_right (inf_le_left.trans inf_le_right)
          (sym (inf_le_left.trans inf_le_left))
  · intro s
    apply top_unique
    rw [← least_covers e he s]
    apply iSup_le
    intro i
    apply split (u i)
    · have HH : (repeatVal e i)ᶜ ⊓ eqVal (e i) s ⊓ u i ≤
          (⨆ j, u j ⊓ eqVal (a j) (e i)) := by
        rw [← hu i, inf_sup_left]
        refine sup_le ?_ inf_le_right
        exact ((le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans
          compl_inf_eq_bot.le).trans bot_le
      rw [← inf_eq_left.mpr HH, inf_iSup_eq]
      apply iSup_le
      intro j
      apply le_iSup_of_le j
      exact trans ((inf_le_right.trans inf_le_left).trans (hl j))
        (trans (inf_le_right.trans inf_le_right)
          (inf_le_left.trans (inf_le_left.trans inf_le_right)))
    · exact le_iSup_of_le i (trans (inf_le_right.trans (hr i)) (inf_le_left.trans inf_le_right))

end BV
end FixedCardinal
