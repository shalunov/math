import IUGregoryActualNamedSchedulerBasis
import IUGregoryActualSolveMarkedFormula
import IUGregoryActualServeMarkedIndexedTest
import IUGregoryActualFreshTheoryLegalTransport
import IUGregoryActualCanonicalSemanticClosures
import IUGregoryActualNamedSemanticClosedSeed
import IUGregoryActualIndexedCountableMarkedRoster
import IUGregoryActualSemanticReadBank
import IUGregoryActualOriginalRelationLiteralLegal
import IUGregoryActualFiniteNamedEqualityLegal

open Set Function
open scoped Classical

namespace InvariantsUniversality.GregoryFragment
namespace RawBank

/-- Saturation refers to every literally represented tagged type
and cut, not to a chosen presentation of its check formula. Two
exact readers for the same represented families have identical
saturation obligations because types and slices are identical. -/
theorem OriginalTaggedTestRead.holds_iff
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {P : SubformulaFragment}
    {wf : WellFounded B.Depends} {n J : ℕ} {types : ℕ→Set ℕ}
    {D : Type} (R : RelationTape D)
    (Q Q' : OriginalTaggedTestRead.{0} (E:=E) B wf nums P n J types) :
    Q.Q.holds R ↔ Q'.Q.holds R := by
  constructor
  · intro holds t hLocal
    have loc (c : {v : ℕ // RawTaggedTypeCut (rawMem E) J types v}) :
        ∃ i a,∀ p∈Q.Q.slices c i,p.realize R (Fin.snoc t a) := by
      obtain ⟨i,a,h⟩ := hLocal c
      refine ⟨i,a,?_⟩
      rw [Q.slices_exact]
      rwa [Q'.slices_exact] at h
    obtain ⟨i,a,h⟩ := holds t loc
    refine ⟨i,a,?_⟩
    rw [Q'.types_exact]
    rwa [Q.types_exact] at h
  · intro holds t hLocal
    have loc (c : {v : ℕ // RawTaggedTypeCut (rawMem E) J types v}) :
        ∃ i a,∀ p∈Q'.Q.slices c i,p.realize R (Fin.snoc t a) := by
      obtain ⟨i,a,h⟩ := hLocal c
      refine ⟨i,a,?_⟩
      rw [Q'.slices_exact]
      rwa [Q.slices_exact] at h
    obtain ⟨i,a,h⟩ := holds t loc
    refine ⟨i,a,?_⟩
    rw [Q.types_exact]
    rwa [Q'.types_exact] at h

end RawBank
namespace NamedCommitment

/-- From an actual Legal and acceptable closed seed, construct a
same-carrier expansion saturated for all represented indexed
tests in the fixed original language. Every move in the one
fair finite-to-countable schedule is constructed above. The
theorem does not supply the existence of the initial saturated
base, or the finite-pair Legal seed for Gregory's Γ bootstrap. -/
theorem actual_fair_expansion_from_closed_seed
    {D : Type} [Countable D] [Nonempty D] (R : RelationTape D)
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} (F : ActualNamedSchedulerBasis E nums)
    (rawWF : WellFounded (rawMem E))
    (atLabel : F.basis.atom=nums 0) (idLabel : F.basis.eqSym=nums 0)
    (negLabel : F.basis.neg=nums 1) (binderLabel : F.basis.binder=nums 2)
    (allLabel : F.basis.all=nums 3)
    (B : RawBank) (wf : WellFounded B.Depends)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (sat : ∀ n J (T : ActualOriginalIndexedTheory (E:=E) nums B (n+1) J),
      ∀ check : RawBank.OriginalTaggedTestRead.{0} (E:=E) B wf nums
        (RawBank.originalMarkedSubformulaFragment wf parser F.basis.standard.nat_injective)
        n J T.typeRoots,check.Q.holds R)
    (Γ : Set (Formula 0)) (legalΓ : Nonempty (ActualOriginalAdmittedTheory.{0} (E:=E) nums B 0 Γ))
    (acceptΓ : AcceptableCommitment (RawBank.originalMarkedSubformulaFragment wf parser F.basis.standard.nat_injective)
      finitePairBaseReduct R Γ Fin.elim0) :
    ∃ I : RelationTape D, finitePairBaseReduct D I=R ∧ theoryRealizes Γ I Fin.elim0 ∧
      ∀ n J (T : ActualOriginalIndexedTheory (E:=E) nums B (n+1) J),
        ∀ check : RawBank.OriginalTaggedTestRead.{0} (E:=E) B wf nums
          (RawBank.originalMarkedSubformulaFragment wf parser F.basis.standard.nat_injective)
          n J T.typeRoots,check.Q.holds I := by
  let K := F.basis
  let M := rawMem E
  let P := RawBank.originalMarkedSubformulaFragment wf parser K.standard.nat_injective
  let Legal : (n : ℕ)→Set (Formula n)→Prop :=
    fun n Γ=>Nonempty (ActualOriginalAdmittedTheory.{0} (E:=E) nums B n Γ)
  let State := NamedCommitment P finitePairBaseReduct R Legal
  have tags : DirectSyntaxTags M (nums 0) K.unary (nums 3) := by
    simpa only [K,atLabel,allLabel] using K.tags
  have hn : M (nums 1) K.unary := by simpa only [K,negLabel] using K.negUnary
  have hb : M (nums 2) K.unary := by simpa only [K,binderLabel] using K.binderUnary
  have hnb : nums 1≠nums 2 := by simpa only [K,negLabel,binderLabel] using K.negBinder
  let W := ActualMarkedTestDescriptor (E:=E) nums B
  let job := ActualMarkedTestDescriptor.selectTest.{0} wf parser K.standard tags hn hb hnb K.pair K.sep K.union
  have hFalse n := ActualMarkedFormulaRead.actual_semantic_false_in_fragment.{0}
    K.standard wf parser tags hn hb hnb K.pair K.ins n
  have hAll (n : ℕ) (p : Formula (n+1)) (hp : p∈P.formulas (n+1)) :=
    ActualMarkedFormulaRead.actual_semantic_all_in_fragment.{0}
      K.standard wf parser tags hn hb hnb K.pair K.ins hp
  have hEqImp (n : ℕ) (t : Fin n→D) (q : Formula n) (hq : q∈P.formulas n) :=
    ActualMarkedFormulaRead.actual_semantic_name_imp_in_fragment.{0}
      K.standard wf parser tags hn hb hnb K.pair K.ins t hq
  have hAtom (n k l : ℕ) (j : Fin k→Fin n) (q : Formula n) (hq : q∈P.formulas n) :=
    ActualMarkedFormulaRead.actual_semantic_both_atom_imps_in_fragment.{0} (l:=l)
      K.standard wf parser tags hn hb hnb K.pair K.ins j hq
  have bank (A : State) : ∃ V : Set (Formula A.width), V ⊆ P.formulas A.width ∧
      ∀ (X : Type) (I : RelationTape X) (t : Fin A.width→X),
        theoryRealizes A.theory I t ↔ theoryRealizes V I t := by
    obtain ⟨O⟩ := A.legal
    exact O.semantic_read_bank wf parser K.standard tags hn hb hnb
  have append (A : State) (a : D) : Legal (A.width+1)
      (insert (Formula.nameEqualityDiagram (Fin.snoc A.names a)) (theoryWithFreshType A.theory ∅)) := by
    obtain ⟨O⟩ := A.legal
    obtain ⟨eq⟩ := actual_name_equality_diagram_is_legal K.standard parser tags hn hb hnb K.pair K.ins
      (Fin.snoc A.names a)
    exact O.append_named_point_legal parser K.standard tags hn hb hnb K.extensional rawWF K.pair K.coll K.sep
      K.union K.ins A.names a eq
  have atomLegal (A : State) (k l : ℕ) (j : Fin k→Fin A.width) (negative : Bool) :
      Legal A.width (insert (if negative then (Formula.relation (l+5) j).neg else Formula.relation (l+5) j)
        A.theory) := by
    obtain ⟨O⟩ := A.legal
    obtain ⟨s⟩ := actual_original_relation_literal_is_legal K.standard parser tags hn hb hnb K.pair K.ins
      (l+5) j negative
    simpa using s.union_exists O K.pair
  obtain ⟨I,hRed,hΓ,hJobs⟩ := fair_expansion_from_closed_seed_of_semantic_tests
    (P:=P) (B:=P) (Legal:=Legal) (W:=W) (fun d=>(job d).Q) Γ legalΓ acceptΓ bank hFalse
    (fun d i=>(job d).types_in_fragment i) hAll (fun n t q hp=>hEqImp n t q hp) append
    (fun A k l j q hp=>(hAtom A.width k l j q hp).1) (fun A k l j q hp=>(hAtom A.width k l j q hp).2)
    (fun A k l j=>atomLegal A k l j false) (fun A k l j=>atomLegal A k l j true)
    (fun n p hp A pos j=>solve_actual_marked_formula_at R F rawWF atLabel idLabel negLabel binderLabel allLabel
      B wf parser sat A pos j p hp)
    (fun d A _ j=>serve_actual_marked_test_at R F rawWF atLabel idLabel negLabel binderLabel allLabel
      B wf parser sat d.indexed (job d) A j)
  refine ⟨I,hRed,hΓ,?_⟩
  intro n J T Q
  let d : W := ⟨(n,J,T.typeParam,T.q),T.typedMarked⟩
  have same : d.indexed=T := by cases T; rfl
  have transport {types : ℕ→Set ℕ} (e : types=T.typeRoots)
      (U : RawBank.OriginalTaggedTestRead.{0} (E:=E) B wf nums P n J types)
      (h : U.Q.holds I) : Q.Q.holds I := by
    subst types
    exact (RawBank.OriginalTaggedTestRead.holds_iff I U Q).mp h
  exact transport (congrArg (fun U : ActualOriginalIndexedTheory (E:=E) nums B (n+1) J=>U.typeRoots) same)
    (job d) (hJobs d)

end NamedCommitment
end InvariantsUniversality.GregoryFragment
