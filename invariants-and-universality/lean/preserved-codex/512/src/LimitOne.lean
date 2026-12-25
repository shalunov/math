import ReplacingClasses

/-!
Invariants and Universality, Corollary 5.1.2, ind:test, lines 120–123
and 130–133 of Independent-Classes.tex. This is the product reduction
at a countable limit, given one realization of each selected type.
-/

open FirstOrder
open scoped FirstOrder

namespace IU.Ch5

variable {L : Language.{0,0}} [Countable L.Symbols] {B I : Type}
    [L.Structure B] [Infinite B] {e : L.Formula Bool} {r : I → B}

/-- Repeat the same input model in all classes carrying its type. Each row
can be read back since its given representative lies in the reference model.
No multiplicity assumption on the chosen types is required. -/
theorem limit_one [Countable B] [Countable I]
    (T : L.Theory) [B ⊨ T] (complete : T.IsComplete) (H : Hypotheses e r) :
    ∃ G : (∀ i, Component H.signature i) → Models H.signature ℕ, Measurable G ∧
      ∀ x y, (∀ i, LocIso (x i) (y i)) ↔ Isomorphic (G x) (G y) := by
  obtain ⟨A, hA, ⟨u⟩, F, hF, _, hmatch⟩ := (replacing_classes T complete H).1
  have covers : Function.Surjective A.lab := by
    intro i
    have hm : H.signature.tag (diag (r i)) = some i :=
      H.chosen.mark_iff.mpr fun _ _ _ => Iff.rfl
    have hb : diag (r i) ∈ A.B := by
      rw [hA]
      exact Set.mem_range_self _
    obtain ⟨j, hj⟩ := A.cover _ hb (by simp [hm])
    exact ⟨j, Option.some.inj <|
      (A.mark j).symm.trans ((H.signature.invariant hj).symm.trans hm)⟩
  let copies : (∀ i, Component H.signature i) → A.Input := fun x j => x (A.lab j)
  have hcopies : Measurable copies :=
    Measurable.of_eval fun j => measurable_pi_apply (A.lab j)
  obtain ⟨G, hG, hIso⟩ := renumber H.signature u
  refine ⟨G ∘ F ∘ copies, hG.comp (hF.comp hcopies), fun x y => ?_⟩
  change _ ↔ Isomorphic (G (F (copies x))) (G (F (copies y)))
  rw [hIso, hmatch]
  constructor
  · intro h
    exact ⟨Equiv.refl _, fun _ => rfl, fun j => h (A.lab j)⟩
  · rintro ⟨d, hd, h⟩ i
    obtain ⟨j, rfl⟩ := covers i
    have hj : LocIso (x (A.lab j)) (y (A.lab (d j))) := h j
    rw [← hd j] at hj
    exact hj

end IU.Ch5

#print axioms IU.Ch5.limit_one
