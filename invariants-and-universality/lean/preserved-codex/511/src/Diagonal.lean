import FirstOrder
import Mathlib.ModelTheory.Definability

/-! The elementary copy of B in the ultrapower, Independent-Classes.tex,
`ind:thm:class`, lines 60–61. -/

open FirstOrder Filter

namespace IU.Ch5

abbrev Up (B : Type) := (hyperfilter ℕ : Filter ℕ).Product (fun _ => B)

/-- The constant sequence embedding into the ultrapower. -/
noncomputable def diag {B : Type} (x : B) : Up B :=
  Quotient.mk ((hyperfilter ℕ : Filter ℕ).productSetoid (fun _ => B)) (fun _ => x)

theorem diag_injective {B : Type} : Function.Injective (diag (B := B)) := by
  intro x y h
  have e : ∀ᶠ _ in (hyperfilter ℕ : Filter ℕ), x = y := Quotient.exact h
  exact eventually_const.mp e

/-- On diagonal parameters a single coordinate of the witness suffices.
Łoś's theorem then sends its constant sequence back to the ultrapower. -/
theorem diagonal (L : Language.{0,0}) {B : Type} [L.Structure B] [Nonempty B]
    [Countable B] [Infinite B] {I : Type} (T : Theory (Up B) I)
    (hD : ∀ (α : Type) [Finite α] (P : (α → Up B) → Prop), P ∈ T.D α →
      (∅ : Set (Up B)).Definable L P) :
    (Set.range (diag (B := B))).Countable ∧ (Set.range (diag (B := B))).Infinite ∧
      Elementary T (Set.range (diag (B := B))) := by
  refine ⟨Set.countable_range _, Set.infinite_range_of_injective diag_injective, ?_⟩
  intro α _ P hp x hx h
  obtain ⟨φ, hφ⟩ := Set.empty_definable_iff.mp (hD _ P hp)
  obtain ⟨z, hz⟩ := Classical.axiomOfChoice hx
  have ez : diag ∘ z = x := funext hz
  subst x
  have los (w : ℕ → B) :
      P (plug (Quotient.mk ((hyperfilter ℕ : Filter ℕ).productSetoid (fun _ => B)) w)
        (diag ∘ z)) ↔ ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), φ.Realize (plug (w n) z) := by
    let v := plug w (fun i : α => fun _ : ℕ => z i)
    have lhs : (fun a => (v a : Up B)) =
        plug (Quotient.mk ((hyperfilter ℕ : Filter ℕ).productSetoid (fun _ => B)) w)
          (diag ∘ z) := by
      funext a
      cases a <;> rfl
    have rhs (n : ℕ) : (fun a => v a n) = plug (w n) z := by
      funext a
      cases a <;> rfl
    rw [show P = Set.ofPred φ.Realize from hφ]
    simpa only [lhs, rhs, Set.ofPred] using!
      Language.Ultraproduct.realize_formula_cast (M := fun _ => B) (u := hyperfilter ℕ) φ v
  obtain ⟨y, hy⟩ := h
  obtain ⟨w, rfl⟩ := Quotient.mk_surjective y
  obtain ⟨n, hn⟩ := ((los w).mp hy).exists
  exact ⟨diag (w n), Set.mem_range_self _, (los (fun _ => w n)).mpr (Eventually.of_forall fun _ => hn)⟩

end IU.Ch5

#print axioms IU.Ch5.diag_injective
#print axioms IU.Ch5.diagonal
