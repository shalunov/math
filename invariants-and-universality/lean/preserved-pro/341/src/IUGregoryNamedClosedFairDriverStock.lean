import IUGregoryNamedClosedSeedStock
import IUGregoryNamedActualTupleRequestStock
import IUGregoryNamedFairModelStock
import IUGregoryNamedOldAtomStock
import IUGregoryWitnessedPairBootstrapStock

open Set Function
open scoped Classical
universe u v w w'

namespace InvariantsUniversality.GregoryFragment
namespace NamedCommitment

variable {D : Type u} {P B : SubformulaFragment} {R : RelationTape D}
variable {Legal : (n : ℕ) → Set (Formula n) → Prop}
local notation "State" => NamedCommitment P finitePairBaseReduct R Legal

/-- From one genuinely acceptable closed seed, name an actual old
element and run the actual countable expansion. Formula and test
moves below work on current finite slots; requesting all actual
tuples, both signs of the old predicates and a positive-width start
are proved, not supplied as a finished final model. -/
theorem fair_expansion_from_closed_seed [Countable D] [Nonempty D]
    {W : Type v} [Countable W]
    {arity : W→ℕ} {J : W→Type w} {C : W→Type w'}
    (suite : ∀ w, UniformSaturationTest B (arity w) (J w) (C w))
    (Γ : Set (Formula 0)) (hΓ : Legal 0 Γ)
    (hAccept : AcceptableCommitment P finitePairBaseReduct R Γ Fin.elim0)
    (hRead : ∀ S : State,S.theory ⊆ B.formulas S.width)
    (hFalse : ∀ n,Formula.pureFalse n∈P.formulas n)
    (hTypes : ∀ w j,(suite w).types j ⊆ B.formulas (arity w+1))
    (hAll : ∀ n p,p∈P.formulas (n+1) → p.allOne∈P.formulas n)
    (hEqImp : ∀ n (t : Fin n→D) q,q∈P.formulas n →
      (Formula.nameEqualityDiagram t).gImp q∈P.formulas n)
    (hAppend : ∀ (A : State) (a : D), Legal (A.width+1)
      (insert (Formula.nameEqualityDiagram (Fin.snoc A.names a)) (theoryWithFreshType A.theory ∅)))
    (hAtomTrue : ∀ (A : State) k l (j : Fin k→Fin A.width) q,q∈P.formulas A.width →
      (Formula.relation l j).gImp q∈P.formulas A.width)
    (hAtomFalse : ∀ (A : State) k l (j : Fin k→Fin A.width) q,q∈P.formulas A.width →
      (Formula.relation l j).neg.gImp q∈P.formulas A.width)
    (hAtomTrueLegal : ∀ (A : State) k l (j : Fin k→Fin A.width), Legal A.width
      (insert ((Formula.relation (n:=k) (k:=k) (l+5) id).renameSlots j) A.theory))
    (hAtomFalseLegal : ∀ (A : State) k l (j : Fin k→Fin A.width), Legal A.width
      (insert ((Formula.relation (n:=k) (k:=k) (l+5) id).neg.renameSlots j) A.theory))
    (hFormula : ∀ n (p : Formula n), p∈B.formulas n → ∀ (A : State), 0<A.width → ∀ (j : Fin n→Fin A.width),
      ∃ Z : State,Z.Refines A ∧ Z.FormulaSolved p (A.names∘j))
    (hTest : ∀ w (A : State), 0<A.width → ∀ (j : Fin (arity w)→Fin A.width),
      ∃ Z : State,Z.Refines A ∧ Z.TestServed (suite w) (A.names∘j)) :
    ∃ I : RelationTape D, finitePairBaseReduct D I=R ∧
      theoryRealizes Γ I Fin.elim0 ∧ ∀ w,(suite w).holds I := by
  let start : State := closedSeed Γ hΓ hAccept
  let a : D := Classical.choice inferInstance
  obtain ⟨A,hStart,hPos⟩ := begin_with_one_old_name Γ hΓ hAccept a
    (hAll 0) (hAppend start a) (hEqImp _ _)
  have names (a' : D) : Request (fun S : State=>a'∈range S.names) :=
    ⟨fun S=>S.append_named_point a' (hAll _) (hAppend S a') (hEqImp _ _)⟩
  have formulas n (p : Formula n) (hp : p∈B.formulas n) (t : Fin n→D) :
      Request (fun S : State=>S.FormulaSolved p t) :=
    Request.at_nonempty_tuple (fun s S=>S.FormulaSolved p s) names (hFormula n p hp) t
  have atoms k l (t : Fin k→D) : Request (fun S : State=>S.OldAtomSolved k l t) :=
    Request.at_actual_tuple (fun s S=>S.OldAtomSolved k l s) names
      (fun S j=>S.serve_old_atom_at k l j (hAtomTrue S k l j) (hAtomFalse S k l j)
        (hAtomTrueLegal S k l j) (hAtomFalseLegal S k l j)) t
  have tests w (t : Fin (arity w)→D) : Request (fun S : State=>S.TestServed (suite w) t) :=
    Request.at_nonempty_tuple (fun s S=>S.TestServed (suite w) s) names (hTest w) t
  obtain ⟨I,hBase,hI,hSat⟩ := fair_same_carrier_model A hPos B suite hRead hFalse hTypes
    names formulas atoms tests
  exact ⟨I,hBase,reads_closedSeed hStart hI,hSat⟩

/-- The raw final tape really is a same-carrier finite expansion of
the unchanged old reduct, not just equivalent on the source σ.
Consequently every saturation statement is on the actual canonical
finite expansion, including all typed formulas it was asked to test. -/
theorem witnessed_fair_tape_recovers (sigma : Formula 0) (I : RelationTape D)
    (hBase : finitePairBaseReduct D I=R)
    (h : theoryRealizes (witnessedFinitePairTheory P sigma) I Fin.elim0) :
    ∃ (C : FiniteTapeCodec D) (E : D→D→Prop),
      C.expand (R.addEdge E)=I ∧ sigma.realize R Fin.elim0 ∧
        theoryRealizes (finiteExpansionPairTheory P) (C.expand (R.addEdge E)) Fin.elim0 := by
  obtain ⟨C,E,hShape,hSigma,hPair⟩ := witnessedFinitePairTheory_recovers P sigma I h
  rw [hBase] at hShape hSigma
  refine ⟨C,E,hShape,hSigma,?_⟩
  simpa only [hShape] using hPair

end NamedCommitment
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.NamedCommitment.fair_expansion_from_closed_seed
#print axioms InvariantsUniversality.GregoryFragment.NamedCommitment.witnessed_fair_tape_recovers
