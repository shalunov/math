import Induced
import NaturalModels

/-!
Independent-Classes.tex, lines 18–24 and 45–50. The countable models of
the induced theory map measurably into the input space for replacement.
-/

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
open scoped FirstOrder

namespace IU.Ch5

private theorem relation_iso {M I : Type} (S : Theory M I) (X Y : Type)
    [(inducedLang S).Structure X] [(inducedLang S).Structure Y] :
    Nonempty (X ≃[inducedLang S] Y) ↔ CodeIso (T := S)
      (fun n p (x : Fin n → X) => RelMap (L := inducedLang S) (n := n) p x)
      (fun n p (y : Fin n → Y) => RelMap (L := inducedLang S) (n := n) p y) := by
  constructor
  · rintro ⟨e⟩
    exact ⟨e.toEquiv, fun _ p x => (e.map_rel p x).symm⟩
  · rintro ⟨e, h⟩
    exact ⟨⟨e, fun {_} f => Empty.elim f, fun {n} p x => (h n p x).symm⟩⟩

/-- Read off the interpretations of all named relations. Each coordinate
is a single atomic formula evaluation. The language has no functions, so
a permutation preserving these coordinates already gives an isomorphism. -/
theorem induced_reduction {M I : Type} (S : Theory M I) (rich : Rich S)
    {i : I} {c : M} (hc : S.tag c = some i) :
    ∃ f : NatModel (inducedTheory S c) → Component S i, Measurable f ∧
      ∀ x y, NatIso x y ↔ LocIso (f x) (f y) := by
  let code (x : NatModel (inducedTheory S c)) : Code S ℕ :=
    @relationCode M I S x.str
  have valid (x : NatModel (inducedTheory S c)) :
      ∃ p : Component S i, p.val = code x := by
    let := x.str
    have : ℕ ⊨ inducedTheory S c := x.models
    exact (component_iff rich hc (code x)).mpr (induced_local S c)
  choose f hf using valid
  refine ⟨f, ?_, fun x y => ?_⟩
  · have hcode : Measurable code := by
      refine Measurable.of_eval fun n => Measurable.of_eval fun p =>
        Measurable.of_eval fun a => ?_
      let φ := Relations.formula (L := inducedLang S) (n := n) p (fun j => Term.var j)
      have eq : (fun x => code x n p a) = (fun x => x.truth n φ a) := by
        funext x
        let := x.str
        exact propext (Formula.realize_rel (R := p) (ts := fun j => Term.var j)
          (L := inducedLang S) (v := a)).symm
      rw [eq]
      exact measurable_truth _ _ _ _
    have hval : Measurable fun x => (f x).val := (funext hf).symm ▸ hcode
    exact hval.subtype_mk
  · unfold LocIso
    rw [hf x, hf y]
    exact @relation_iso M I S ℕ ℕ x.str y.str

end IU.Ch5

#print axioms IU.Ch5.induced_reduction
