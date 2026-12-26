import IUCore

/-! External weak Borel reductions on the two genuine random domains. -/
noncomputable section

namespace IU1082

open MeasureTheory Set
open InvariantsUniversality.JPCube (Cantor fairHaar)
open scoped Classical ENNReal

variable {M N : ZFSet.{0}}

/-- A countable-to-one Borel homomorphism on the indicated subspaces. -/
structure Weak (B : RandomModel N) (A : RandomModel M) (f : R N → R M) : Prop where
  measurable : Measurable f
  fibres : ∀ y : R M, {x | f x = y}.Countable
  hom : ∀ x y : R N, B.E x y → A.E (f x) (f y)
variable {s t : Set Cantor} (f : s → t)

def observation (x : Cantor) : Cantor :=
  if hx : x ∈ s then (f ⟨x,hx⟩).val else fun _ => false

theorem observation_apply {x : Cantor} (hx : x ∈ s) :
    observation f x = f ⟨x,hx⟩ := dite_eq_left hx

theorem measurable_observation (hs : MeasurableSet s) (hf : Measurable f) :
    Measurable (observation f) :=
  Measurable.dite (measurable_subtype_coe.comp hf) measurable_const hs

theorem observation_fibres (hf : ∀ y : t, {x | f x = y}.Countable)
    (y : Cantor) :
    {p : Cantor × Fin 1 | p.1 ∈ s ∧ observation f p.1 = y}.Countable := by
  by_cases hy : y ∈ t
  · apply ((hf ⟨y,hy⟩).image (fun x => (x.val, (0 : Fin 1)))).mono
    rintro ⟨x,i⟩ ⟨hx,he⟩
    change observation f x = y at he
    rw [observation_apply f hx] at he
    exact ⟨⟨x,hx⟩, Subtype.ext he, Prod.ext rfl (Subsingleton.elim _ _)⟩
  · apply Set.countable_empty.mono
    rintro ⟨x,i⟩ ⟨hx,he⟩
    change observation f x = y at he
    rw [observation_apply f hx] at he
    exact (hy (he ▸ (f ⟨x,hx⟩).property)).elim

end IU1082
