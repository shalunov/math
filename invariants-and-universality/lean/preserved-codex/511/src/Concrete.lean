import Transfer
import Jumps
import Enumerate
import LocalCodes
import Genuine

open FirstOrder Filter
open scoped FirstOrder
namespace IU.Ch5

variable {L : Language.{0,0}} {B I : Type} [L.Structure B] [Infinite B]

/-- Representatives r in the given countable model B. The quotient types
and separation are tested in its countably saturated elementary extension.
This uses exactly one formula e over the empty set. -/
structure Hypotheses (e : L.Formula Bool) (r : I → B) : Prop where
  equivalence : Equivalence (relation (M := Up B) e)
  distinct : ∀ {i j}, Same L (relation e) (diag (r i)) (diag (r j)) → i = j
  separated : ∀ i, Separated L (relation e) (diag (r i))
  infinite : ∀ i, {x : Up B | relation e x (diag (r i))}.Infinite

namespace Hypotheses
variable {e : L.Formula Bool} {r : I → B} (H : Hypotheses e r)

include H in
omit [Infinite B] in
theorem chosen : Chosen L (relation e) (diag ∘ r) where
  equiv := H.equivalence
  defined := by
    apply Set.empty_definable_iff.mpr
    refine ⟨e,?_⟩
    funext x
    change e.Realize (fun b => if b then x true else x false) = e.Realize x
    exact congrArg _ (funext fun b => by cases b <;> rfl)
  distinct := H.distinct
  separated := H.separated
  infinite := H.infinite

variable [Countable L.Symbols]

noncomputable abbrev signature := H.chosen.theory

theorem rich : Rich H.signature := by
  refine rich_firstOrder L H.signature ?_
  intro α _ P hp
  obtain ⟨φ,hφ⟩ := Set.empty_definable_iff.mp (show (∅ : Set (Up B)).Definable L P from hp)
  exact ⟨φ,fun x => iff_of_eq (congrFun hφ x)⟩

theorem local_criterion (i : I) (q : Code H.signature ℕ) :
    (∃ p : Component H.signature i, p.val = q) ↔ LocalTheory H.signature (diag (r i)) q :=
  component_iff H.rich (H.chosen.mark_iff.mpr (fun _ _ _ => Iff.rfl)) q

theorem actual_model (T : L.Theory) [B ⊨ T] {U : Type} (q : Models H.signature U) :
    ∃ f : U → Up B, Function.Injective f ∧ diagram H.signature f = q.val ∧
      ∃ N : L.ElementarySubstructure (Up B), (N : Set (Up B)) = Set.range f ∧ (N ⊨ T) := by
  obtain ⟨f,hf,hq,N,hn⟩ := elementary_realization L H.signature (fun _ _ _ h => h) q
  exact ⟨f,hf,hq,N,hn,(N.theory_model_iff T).mpr (up_model T)⟩

end Hypotheses
end IU.Ch5

#print axioms IU.Ch5.Hypotheses.rich
#print axioms IU.Ch5.Hypotheses.local_criterion
#print axioms IU.Ch5.Hypotheses.actual_model
