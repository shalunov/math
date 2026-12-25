import LimitHull
import ReadModel
import LocalReduction

/-! Successor and countable product steps in Corollary 5.1.2,
`ind:test`, Independent-Classes.tex, lines 113–123 and 128–133. -/

open FirstOrder
open scoped FirstOrder

namespace IU.Ch5

/-- A comparison on a measurable space of input codes. -/
structure Comparison where
  X : Type
  ms : MeasurableSpace X
  rel : X → X → Prop

attribute [instance] Comparison.ms

/-- The Friedman–Stanley jump compares the sets of represented classes. -/
def Comparison.jump (R : Comparison) : Comparison where
  X := ℕ → R.X
  ms := inferInstance
  rel x y := (∀ n, ∃ m, R.rel (x n) (y m)) ∧ (∀ m, ∃ n, R.rel (x n) (y m))

/-- At a limit, each coordinate has its own comparison. -/
def Comparison.product (R : ℕ → Comparison) : Comparison where
  X := ∀ i, (R i).X
  ms := inferInstance
  rel x y := ∀ i, (R i).rel (x i) (y i)

/-- A Borel reduction to isomorphism of countable models on ℕ. -/
def Solves (R : Comparison) {L : Language.{0,0}} (T : L.Theory) : Prop :=
  ∃ f : R.X → NatModel T, Measurable f ∧ ∀ x y, R.rel x y ↔ NatIso (f x) (f y)

private theorem solve_component {M I : Type} {S : Theory M I} (rich : Rich S)
    {c : M} {i : I} (mark : S.tag c = some i) {R : Comparison}
    (ih : Solves R (inducedTheory S c)) :
    ∃ f : R.X → Component S i, Measurable f ∧ ∀ x y, R.rel x y ↔ LocIso (f x) (f y) := by
  obtain ⟨f, mf, hf⟩ := ih
  obtain ⟨g, mg, hg⟩ := induced_reduction S rich mark
  exact ⟨g ∘ f, mg.comp mf, fun x y => (hf x y).trans (hg (f x) (f y))⟩

variable {L : Language.{0,0}} [Countable L.Symbols] {B : Type} [L.Structure B]
  [Infinite B] {e : L.Formula Bool} {T : L.Theory} [B ⊨ T]

/-- Reading the original language never uses the labels. The family with
no labels has exactly the same definable sets and global diagrams. -/
private theorem ambient {I : Type} {r : I → Up B} (C : Chosen L (relation e) r) :
    Rich C.theory ∧ ∃ G : Models C.theory ℕ → NatModel T, Measurable G ∧
      ∀ x y, Isomorphic x y ↔ NatIso (G x) (G y) := by
  have H : Hypotheses e (Empty.elim : Empty → B) :=
    ⟨C.equiv, fun {i _} _ => Empty.elim i, fun i => Empty.elim i, fun i => Empty.elim i⟩
  exact ⟨H.rich, H.read_models T⟩

/-- Lift the reduction on the induced theory coordinatewise, then use the
one-type replacement theorem with the specified multiplicity demand. -/
theorem successor_step {r : Unit → Up B} (C : Chosen L (relation e) r)
    (complete : T.IsComplete) (demand : Admits T e (r ())) {R : Comparison}
    (ih : Solves R (inducedTheory C.theory (r ()))) : Solves R.jump T := by
  have : Infinite (Up B) := Infinite.of_injective diag diag_injective
  have : Up B ⊨ T := up_model T
  obtain ⟨rich, G, mG, hG⟩ := ambient (T := T) C
  have mark : C.theory.tag (r ()) = some () := C.mark_iff.mpr fun _ _ _ => Iff.rfl
  obtain ⟨f, mf, hf⟩ := solve_component rich mark ih
  obtain ⟨F, mF, hF⟩ := one_jump rich (C.many_of_admits complete () demand)
  let row (x : ℕ → R.X) := f ∘ x
  have mrow : Measurable row := Measurable.of_eval fun j => mf.comp (measurable_pi_apply j)
  have matchRow (x y : ℕ → R.X) : R.jump.rel x y ↔ Jump (row x) (row y) := by
    simp only [Comparison.jump, Jump, row, Function.comp_apply, hf]
  refine ⟨G ∘ F ∘ row, mG.comp (mF.comp mrow), fun x y => ?_⟩
  exact (matchRow x y).trans ((hF (row x) (row y)).trans (hG _ _))

/-- A single ambient realization per type suffices at the limit. The
countable reference model is supplied by the elementary hull. -/
theorem limit_step {r : ℕ → Up B} (C : Chosen L (relation e) r)
    {R : ℕ → Comparison} (ih : ∀ i, Solves (R i) (inducedTheory C.theory (r i))) :
    Solves (Comparison.product R) T := by
  have : Infinite (Up B) := Infinite.of_injective diag diag_injective
  obtain ⟨rich, G, mG, hG⟩ := ambient (T := T) C
  have mark (i : ℕ) : C.theory.tag (r i) = some i := C.mark_iff.mpr fun _ _ _ => Iff.rfl
  choose f mf hf using fun i => solve_component rich (mark i) (ih i)
  obtain ⟨F, mF, hF⟩ := limit_hull C.theory rich (fun i => ⟨r i, mark i⟩)
  let rows (x : ∀ i, (R i).X) := fun i => f i (x i)
  have mrows : Measurable rows := Measurable.of_eval fun i => (mf i).comp (measurable_pi_apply i)
  refine ⟨G ∘ F ∘ rows, mG.comp (mF.comp mrows), fun x y => ?_⟩
  exact (forall_congr' fun i => hf i (x i) (y i)).trans
    ((hF (rows x) (rows y)).trans (hG _ _))

end IU.Ch5

#print axioms IU.Ch5.successor_step
#print axioms IU.Ch5.limit_step
