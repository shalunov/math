import IUGregoryActualGammaNativeOperations
import IUGregoryActualGammaFixedAmbientZorn
import IUGregoryActualDirectFalseTapeExactRefutation
import IUGregoryActualCanonicalFormulaRepresentatives
import IUGregoryActualRawFiniteSyntaxObjects
import IUGregoryActualSemanticReadBank
import IUGregoryActualTypedOriginalReadback

open Set Function
open scoped Classical

namespace InvariantsUniversality.GregoryFragment
namespace ActualGammaEnvironment

variable {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} (A : ActualGammaEnvironment E nums B)

include A in
private theorem ordinary_address_read {D : Type} (R : RelationTape D) :
    originalAddressTape nums (addressEqualityTape nums R)=R := by
  funext k l t
  exact propext (addressEqualityTape_at nums A.native.basis.standard.nat_injective R (l+1) t)

/-- Keep the actual physical read and the parser's selected original
formula on the very same carrier and empty assignment. -/
theorem names_closed {sigma : Formula 0} (p : ActualMarkedFormulaRead.{0} (E:=E) nums B sigma) :
    NamedClosedTruth A.P sigma := by
  refine ⟨RawBank.markedSelectedFormula B A.wf nums 0 p.root,
    RawBank.originalMarkedSubformulaFragment_contains_selected A.wf A.parser
      A.native.basis.standard.nat_injective p.typed p.marked,?_⟩
  intro D R
  let I := addressEqualityTape nums R
  have id : ∀ v : Fin 2→D,I 2 (nums 0) v ↔ v 0=v 1 :=
    fun v=>addressEqualityTape_at nums A.native.basis.standard.nat_injective R 0 v
  have hRead := B.originalMarkedParserRow_true_iff A.wf A.native.basis.standard A.parser A.tags
    A.negTag A.binderTag A.neg_ne_binder p.typed p.marked I id Fin.elim0
  have hLiteral := p.truth D I id Fin.elim0
  have e : originalAddressTape nums I=R := A.ordinary_address_read R
  change _ ↔ sigma.realize (originalAddressTape nums I) Fin.elim0 at hLiteral
  have hh := hRead.symm.trans hLiteral
  rw [e] at hh
  exact hh

theorem atoms (k l : ℕ) : (Formula.relation (n:=k) (k:=k) l id)∈A.P.formulas k := by
  obtain ⟨r,hr⟩ := A.native.basis.standard.actual_numeral_argument_atom_tape
    (atom:=nums 0) (sym:=nums (l+1)) A.native.basis.pair A.native.basis.ins (id : Fin k→Fin k)
  have mk := RawBank.mark_physical_atom A.parser hr (.inl ⟨l,rfl⟩)
  have typed : TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) k 0 r :=
    .atomNode hr
  have p := RawBank.originalMarkedSubformulaFragment_contains_selected A.wf A.parser
    A.native.basis.standard.nat_injective typed mk
  have code : B.Codes (r+4) (Formula.relation (nums (l+1)) (id : Fin k→Fin k)) :=
    .relation ((A.parser.2 k r).1 k (nums (l+1)) id hr)
  unfold RawBank.markedSelectedFormula at p
  rw [Nat.add_zero, (B.formulaOfWF_codes A.wf k (r+4)).read_unique code] at p
  change Formula.recoverPhysicalRelation nums (nums (l+1)) (id : Fin k→Fin k)∈A.P.formulas k at p
  rwa [Formula.recoverRelation_at_original_symbol nums A.native.basis.standard.nat_injective] at p

/-- On the infinite all-relations-false initial tape, discharge the
actual represented test by the bounded finite-assignment truth run
and the literal original tagged cut. The Infinity root itself is
still named below for the genuine proper-successor construction. -/
theorem pure_empty_saturated {D : Type} [Infinite D] :
    A.AllActualTests (falseOriginalTape D) := by
  let K := A.native.basis
  intro n j T V
  exact original_false_tape_saturated_actual K.standard A.wf K.extensional A.parser
    A.tags A.negTag A.binderTag A.neg_ne_binder A.P T V K.pair K.coll K.sep K.union K.ins

/-- Actual local-reader/Legal/scheduler/transport/typed-pair/Zorn
bind for the countable-to-uncountable implication used by Gregory.
The tested input is the original marked fragment and literal sigma;
both syntax roots are actual and already named. This is not a Borel
recognition theorem for the environment or an omega-model collapse. -/
theorem uncountable_original_model_from_actual_marked_pair
    {X : Type} [Countable X] [Infinite X] {Y : Type} [Countable Y] [Infinite Y]
    (R : RelationTape X) (S : RelationTape Y) (f : X→Y) (hi : Injective f) (hp : ¬Surjective f)
    (elem : ∀ n (p : Formula n),p∈A.P.formulas n → ∀ t,p.realize R t ↔ p.realize S (f∘t))
    (sigma : Formula 0) (p : ActualMarkedFormulaRead.{0} (E:=E) nums B sigma)
    (inf : ActualMarkedFormulaRead.{0} (E:=E) nums B infiniteDomainSentence)
    (hSigma : sigma.realize R Fin.elim0) :
    ∃ (Z : Type) (T : RelationTape Z),¬Countable Z ∧ sigma.realize T Fin.elim0 := by
  have hLegal := ActualOriginalAdmittedTheory.singleton_exists A.native.basis.standard
    A.native.basis.pair sigma p.typed p.marked p.truth
  let pureBase : RelationTape X := fun _ _ _=>False
  exact A.operations.uncountable_literal_of_proper_pair
    (fun d=>(A.test d).exactRead) (fun d i=>(A.test d).types_in_fragment i) A.atoms
    R S f hi hp elem sigma hSigma (A.names_closed p) (A.names_closed inf)
    A.typed_pair_legal (A.typed_bootstrap_legal sigma hLegal)
    pureBase ((A.suite_iff_all_actual pureBase).mpr A.pure_empty_saturated)

end ActualGammaEnvironment
end InvariantsUniversality.GregoryFragment
