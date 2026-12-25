import MarkerMain
import Step
import IUWholePrefixClassUpper

/-!
Independent-Classes.tex, ind:test. The inductive predicate uses only
first-order hypotheses, with no assumed reductions. At a limit there
is just one representative of each specified imaginary type.
-/

open FirstOrder
open scoped FirstOrder
namespace IU.Ch5

variable {L : Language.{0,0}} [Countable L.Symbols] {I B : Type}
    [L.Structure B] [Infinite B] {e : L.Formula Bool} {r : I → Up B}

/-- Realize class types in a countably saturated elementary extension.
Separation is the equivalent finite rectangle condition, lines 26–40. -/
structure Classes (e : L.Formula Bool) (r : I → Up B) : Prop where
  equiv : Equivalence (relation (M := Up B) e)
  distinct : ∀ {i j}, Same L (relation e) (r i) (r j) → i = j
  separated : ∀ i, Separated L (relation e) (r i)

namespace Classes
variable (C : Classes e r)

include C in
omit [Countable L.Symbols] [Infinite B] in
/-- The language and the class are independent of the choice of labels.
This lets us name T_p before knowing the cardinality of the class. -/
theorem unlabelled : Hypotheses e (Empty.elim : Empty → B) :=
  ⟨C.equiv, fun {i _} _ => i.elim, fun i => i.elim, fun i => i.elim⟩

abbrev theoryAt (i : I) := inducedTheory C.unlabelled.signature (r i)

/-- Infinite classes follow from the reductions at the previous steps. -/
theorem chosen (w : ∀ i, Nonempty (NatModel (C.theoryAt i))) :
    Chosen L (relation e) r where
  equiv := C.equiv
  defined := C.unlabelled.chosen.defined
  distinct := C.distinct
  separated := C.separated
  infinite := by
    intro i
    obtain ⟨m⟩ := w i
    let := m.str
    have : ℕ ⊨ C.theoryAt i := m.models
    have : inducedClass C.unlabelled.signature (r i) ⊨ C.theoryAt i := by
      unfold theoryAt inducedTheory
      infer_instance
    have eq := (induced_complete C.unlabelled.signature (r i)).models_elementarily_equivalent
      ℕ (inducedClass C.unlabelled.signature (r i))
    exact Set.infinite_coe_iff.mp (eq.infinite_iff.mp (inferInstance : Infinite ℕ))
end Classes

/-- The three clauses of the type test. A complete theory is required
at each node. The models used to witness a step can have any infinite
cardinality. Only the successor clause needs a multiplicity witness. -/
inductive Pass : {L : Language.{0,0}} → [Countable L.Symbols] → L.Theory → Ordinal.{0} → Prop where
  | one {L : Language.{0,0}} [Countable L.Symbols] {T : L.Theory}
      (complete : T.IsComplete) (n : ℕ) (many : ¬ Countable (T.CompleteType (Fin n))) :
      Pass T 1
  | successor {L : Language.{0,0}} [Countable L.Symbols] {T : L.Theory}
      (complete : T.IsComplete) {B : Type} [L.Structure B] [Infinite B] [B ⊨ T]
      {e : L.Formula Bool} {r : Unit → Up B} (C : Classes e r)
      (demand : Admits T e (r ())) {a : Ordinal.{0}} (previous : Pass (C.theoryAt ()) a) :
      Pass T (a + 1)
  | limit {L : Language.{0,0}} [Countable L.Symbols] {T : L.Theory}
      (complete : T.IsComplete) {B : Type} [L.Structure B] [Infinite B] [B ⊨ T]
      {e : L.Formula Bool} {r : ℕ → Up B} (C : Classes e r)
      {a : Ordinal.{0}} (ha : Order.IsSuccLimit a)
      (b : ℕ → Ordinal.{0}) (pos : ∀ i, 0 < b i) (lo : ∀ i, b i < a)
      (inc : StrictMono b) (cof : ∀ x < a, ∃ i, x ≤ b i)
      (previous : ∀ i, Pass (C.theoryAt i) (b i)) : Pass T a

#print axioms Classes.chosen
#print axioms Pass
end IU.Ch5
