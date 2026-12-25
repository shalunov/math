import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.Hom.CompleteLattice

universe u v w

namespace InvariantsUniversality.HomogeneousHost
open Set Function
open scoped Classical
noncomputable section

variable {B : Type u} {C : Type v} {D : Type w}
  [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra C] [CompleteBooleanAlgebra D]

/-- The product completion is specified by its complete embeddings
and its dense nonzero rectangles. This is not the direct-product
Boolean algebra, whose coordinate images are not independent. -/
structure IndependentBooleanProduct
    (B : Type u) (C : Type v) (D : Type w)
    [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra C] [CompleteBooleanAlgebra D] where
  left : CompleteLatticeHom B D
  right : CompleteLatticeHom C D
  nonzero : ∀ {b : B} {c : C}, b≠⊥ → c≠⊥ → left b ⊓ right c≠⊥
  rectangle : ∀ d : D, d≠⊥ → ∃ (b : B) (c : C), b≠⊥ ∧ c≠⊥ ∧ left b ⊓ right c≤d

namespace IndependentBooleanProduct
variable (P : IndependentBooleanProduct B C D)

def flip : IndependentBooleanProduct C B D where
  left := P.right
  right := P.left
  nonzero hb hc := by rw [inf_comm]; exact P.nonzero hc hb
  rectangle d hd := by
    obtain ⟨b,c,hb,hc,le⟩:=P.rectangle d hd
    exact ⟨c,b,hc,hb,inf_comm (P.right c) (P.left b) ▸ le⟩

theorem inf_compl_nonzero {A : Type*} [BooleanAlgebra A] {p q : A} (h : ¬p≤q) :
    p ⊓ qᶜ≠⊥ := by
  intro e
  apply h
  simpa only [compl_compl] using
    (le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr e) : p≤(qᶜ)ᶜ)

theorem left_reflect_rectangle {b : B} {c : C} {p : B} (hc : c≠⊥)
    (h : P.left b ⊓ P.right c≤P.left p) : b≤p := by
  by_contra hn
  apply P.nonzero (inf_compl_nonzero hn) hc
  apply bot_unique
  calc
    P.left (b⊓pᶜ)⊓P.right c ≤ P.left p ⊓ (P.left p)ᶜ := by
      rw [map_inf,map_compl']
      refine le_inf (le_trans ?_ h) (inf_le_of_left_le inf_le_right)
      exact inf_le_inf inf_le_left le_rfl
    _ = ⊥ := inf_compl_eq_bot'

theorem right_reflect_rectangle {b : B} {c : C} {q : C} (hb : b≠⊥)
    (h : P.left b ⊓ P.right c≤P.right q) : c≤q :=
  P.flip.left_reflect_rectangle hb (by simpa only [flip,inf_comm] using h)

def sameBit (p : B) (q : C) : D :=
  (P.left p ⊓ P.right q) ⊔ ((P.left p)ᶜ ⊓ (P.right q)ᶜ)

theorem sameBit_flip (p : B) (q : C) : P.flip.sameBit q p=P.sameBit p q := by
  simp only [sameBit,flip]
  rw [inf_comm (P.left p) (P.right q),inf_comm (P.left p)ᶜ (P.right q)ᶜ]

theorem sameBit_left_true {b : B} {c : C} {p : B} {q : C}
    (hb : b≠⊥) (hp : b≤p) (h : P.left b⊓P.right c≤P.sameBit p q) : c≤q := by
  apply P.right_reflect_rectangle hb
  have H : P.left b⊓P.right c≤P.left p := inf_le_of_left_le (OrderHomClass.monotone P.left hp)
  calc
    P.left b⊓P.right c ≤ P.left p⊓P.sameBit p q := le_inf H h
    _ ≤ P.right q := by simp [sameBit,inf_sup_left,←inf_assoc]

theorem sameBit_left_false {b : B} {c : C} {p : B} {q : C}
    (hb : b≠⊥) (hp : b≤pᶜ) (h : P.left b⊓P.right c≤P.sameBit p q) : c≤qᶜ := by
  apply P.right_reflect_rectangle hb
  have H : P.left b⊓P.right c≤(P.left p)ᶜ := by
    rw [←map_compl']
    exact inf_le_of_left_le (OrderHomClass.monotone P.left hp)
  calc
    P.left b⊓P.right c ≤ (P.left p)ᶜ⊓P.sameBit p q := le_inf H h
    _ ≤ P.right qᶜ := by simp [sameBit,inf_sup_left,←inf_assoc,map_compl']

theorem sameBit_decide {b : B} {c : C} {p : B} {q : C}
    (hb : b≠⊥) (hc : c≠⊥) (h : P.left b⊓P.right c≤P.sameBit p q) :
    (b≤p ∧ c≤q) ∨ (b≤pᶜ ∧ c≤qᶜ) := by
  by_cases hp : b≤p
  · exact Or.inl ⟨hp,P.sameBit_left_true hb hp h⟩
  · have b' : b⊓pᶜ≠⊥ := inf_compl_nonzero hp
    have qfalse : c≤qᶜ :=
      P.sameBit_left_false b' inf_le_right ((inf_le_inf (OrderHomClass.monotone P.left inf_le_left) le_rfl).trans h)
    have pfalse : b≤pᶜ := P.flip.sameBit_left_false hc qfalse
      (by rw [P.sameBit_flip,inf_comm]; exact h)
    exact Or.inr ⟨pfalse,qfalse⟩

end IndependentBooleanProduct
end
end InvariantsUniversality.HomogeneousHost
