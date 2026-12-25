import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Push
import Mathlib.Logic.Relation

open Set Function
open scoped Classical
universe u v

namespace InvariantsUniversality.GregoryFragment
def rawMem (E : ℕ → ℕ → Bool) (a b : ℕ) : Prop := E a b = true

abbrev WFPart {D : Type u} (R : D → D → Prop) := {a : D // Acc R a}

def wfRel {D : Type u} (R : D → D → Prop) : WFPart R → WFPart R → Prop :=
  fun a b => R a.val b.val

theorem wfPart_extensional {D : Type u} {R : D → D → Prop}
    (hR : ∀ x y, (∀ z, R z x ↔ R z y) → x = y)
    (x y : WFPart R) (h : ∀ z, wfRel R z x ↔ wfRel R z y) : x = y := by
  apply Subtype.ext
  apply hR
  exact fun z => ⟨fun hx => (h ⟨z,x.property.inv hx⟩).mp hx,
    fun hy => (h ⟨z,y.property.inv hy⟩).mpr hy⟩

end InvariantsUniversality.GregoryFragment
