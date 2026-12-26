import Mathlib.ModelTheory.Definability

/-! The only nonlogical symbol is binary membership. All schema instances
use actual Mathlib formulas. A variable assignment may use an arbitrary
set of parameters, but each formula has finite syntax. -/
set_option autoImplicit false
set_option warningAsError true
open FirstOrder Language
namespace IU.SmallTests

inductive Rel : ℕ → Type where
  | member : Rel 2

def L : Language := ⟨fun _ => Empty, Rel⟩
abbrev World (M : Type*) := L.Structure M

universe u w
variable {M : Type u} [L.Structure M] {α : Type w}

def In (x y : M) : Prop :=
  Structure.RelMap (L := L) Rel.member ![x,y]
scoped infix:50 " ∈ₘ " => In

def D (P : (α → M) → Prop) : Prop := ∃ φ : L.Formula α, ∀ v, φ.Realize v ↔ P v

namespace D

theorem atom (i j : α) : D (fun v : α → M => v i ∈ₘ v j) :=
  ⟨Relations.formula₂ (L := L) Rel.member (.var i) (.var j), fun _ => Formula.realize_rel₂⟩

theorem eq (i j : α) : D (fun v : α → M => v i = v j) :=
  ⟨Term.equal (L := L) (.var i) (.var j), fun _ => Formula.realize_equal⟩

variable {P Q : (α → M) → Prop}
theorem neg (h : D P) : D (fun v => ¬ P v) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p.not, fun v => Formula.realize_not.trans (not_congr (hp v))⟩

theorem conj (h : D P) (g : D Q) : D (fun v => P v ∧ Q v) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := g
  exact ⟨p ⊓ q, fun v => Formula.realize_inf.trans (and_congr (hp v) (hq v))⟩

theorem disj (h : D P) (g : D Q) : D (fun v => P v ∨ Q v) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := g
  exact ⟨p ⊔ q, fun v => Formula.realize_sup.trans (or_congr (hp v) (hq v))⟩

theorem imp (h : D P) (g : D Q) : D (fun v => P v → Q v) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := g
  exact ⟨p.imp q, fun v => Formula.realize_imp.trans (imp_congr (hp v) (hq v))⟩

theorem iff (h : D P) (g : D Q) : D (fun v => P v ↔ Q v) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := g
  exact ⟨p.iff q, fun v => Formula.realize_iff.trans (iff_congr (hp v) (hq v))⟩

theorem ex {R : (α → M) → M → Prop}
    (h : D fun v : α ⊕ Unit → M => R (v ∘ Sum.inl) (v (.inr ()))) :
    D (fun v => ∃ x, R v x) := by
  obtain ⟨p,hp⟩ := h
  refine ⟨p.iExs Unit, fun v => Formula.realize_iExs.trans ?_⟩
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨i (), (hp _).mp hi⟩
  · rintro ⟨x,hx⟩
    exact ⟨fun _ => x, (hp _).mpr hx⟩

theorem all {R : (α → M) → M → Prop}
    (h : D fun v : α ⊕ Unit → M => R (v ∘ Sum.inl) (v (.inr ()))) :
    D (fun v => ∀ x, R v x) := by
  obtain ⟨p,hp⟩ := h
  refine ⟨p.iAlls Unit, fun v => Formula.realize_iAlls.trans ?_⟩
  constructor
  · exact fun a x => (hp _).mp (a (fun _ => x))
  · exact fun a i => (hp _).mpr (a (i ()))

end D

def Sub (a b : M) := ∀ x, x ∈ₘ a → x ∈ₘ b

theorem D.sub (a b : α) : D fun v : α → M => Sub (v a) (v b) := by
  unfold Sub
  apply D.all
  apply D.imp
  · apply D.atom
  · apply D.atom

end IU.SmallTests
