import IUGregoryActualNamedSchedulerBasis
import IUGregoryNativeBootstrapLowerAndTypedSuccessor
import IUGregoryActualSameCarrierFairExpansion
import IUGregoryActualUpperTapeSaturationTransfer
import IUGregoryActualPlusFiveLowerSaturationTransfer
import IUGregoryActualWholeBootstrapLegal

open Set Function
open scoped Classical

namespace InvariantsUniversality.GregoryFragment

/-- Literal environment: the actual scheduler basis, standard numerals
and fixed tags, and the actual well-founded original parser. -/
structure ActualGammaEnvironment (E : ℕ→ℕ→Bool) (nums : ℕ→ℕ) (B : RawBank) where
  native : ActualNamedSchedulerBasis E nums
  memWF : WellFounded (rawMem E)
  atLabel : native.basis.atom=nums 0
  idLabel : native.basis.eqSym=nums 0
  negLabel : native.basis.neg=nums 1
  binderLabel : native.basis.binder=nums 2
  allLabel : native.basis.all=nums 3
  wf : WellFounded B.Depends
  parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3)

namespace ActualGammaEnvironment

variable {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank}
  (A : ActualGammaEnvironment E nums B)

noncomputable abbrev P := RawBank.originalMarkedSubformulaFragment A.wf A.parser A.native.basis.standard.nat_injective

theorem tags : DirectSyntaxTags (rawMem E) (nums 0) A.native.basis.unary (nums 3) := by
  simpa only [A.atLabel,A.allLabel] using A.native.basis.tags

theorem negTag : rawMem E (nums 1) A.native.basis.unary := by
  simpa only [A.negLabel] using A.native.basis.negUnary

theorem binderTag : rawMem E (nums 2) A.native.basis.unary := by
  simpa only [A.binderLabel] using A.native.basis.binderUnary

include A in
theorem neg_ne_binder : nums 1≠nums 2 := by
  simpa only [A.negLabel,A.binderLabel] using A.native.basis.negBinder

abbrev W (_A : ActualGammaEnvironment E nums B) := ActualMarkedTestDescriptor (E:=E) nums B

abbrev arity (d : A.W) : ℕ := d.val.1

noncomputable def test (d : A.W) :
    RawBank.OriginalTaggedTestRead.{0} (E:=E) B A.wf nums A.P (A.arity d) d.val.2.1 d.indexed.typeRoots :=
  ActualMarkedTestDescriptor.selectTest.{0} A.wf A.parser A.native.basis.standard A.tags A.negTag
    A.binderTag A.neg_ne_binder A.native.basis.pair A.native.basis.sep A.native.basis.union d

abbrev Legal (_A : ActualGammaEnvironment E nums B) (Γ : Set (Formula 0)) :=
  Nonempty (ActualOriginalAdmittedTheory.{0} (E:=E) nums B 0 Γ)

def AllActualTests {D : Type} (R : RelationTape D) : Prop :=
  ∀ n j (T : ActualOriginalIndexedTheory (E:=E) nums B (n+1) j),
    ∀ V : RawBank.OriginalTaggedTestRead.{0} (E:=E) B A.wf nums A.P n j T.typeRoots,V.Q.holds R

/-- The fixed suite is interchangeable with every exact reader
of every literal indexed test. No semantic predicate is chosen
or added by the enumerator. -/
theorem suite_iff_all_actual {D : Type} (R : RelationTape D) :
    (∀ d,(A.test d).Q.holds R) ↔ A.AllActualTests R := by
  constructor
  · intro h n j T V
    let d : A.W := ⟨(n,j,T.typeParam,T.q),T.typedMarked⟩
    have eq : d.indexed=T := by cases T; rfl
    have send {types : ℕ→Set ℕ} (e : types=T.typeRoots)
        (U : RawBank.OriginalTaggedTestRead.{0} (E:=E) B A.wf nums A.P n j types)
        (hU : U.Q.holds R) : V.Q.holds R := by
      subst types
      exact (RawBank.OriginalTaggedTestRead.holds_iff R U V).mp hU
    exact send (congrArg (fun T : ActualOriginalIndexedTheory (E:=E) nums B (n+1) j=>T.typeRoots) eq)
      (A.test d) (h d)
  · exact fun h d=>h d.val.1 d.val.2.1 d.indexed (A.test d)

/-- The three schematic fields are discharged by actual native
earlier declarations; no extra model-existence or extension field. -/
noncomputable def operations :
    LocalFinitePairOperations A.P A.arity (fun d=>(A.test d).Q) A.Legal where
  fair := by
    intro D hCount hNonempty R Γ legal sat ok
    let : Countable D := hCount
    let : Nonempty D := hNonempty
    obtain ⟨I,hRed,hΓ,hI⟩ := NamedCommitment.actual_fair_expansion_from_closed_seed R A.native
      A.memWF A.atLabel A.idLabel A.negLabel A.binderLabel A.allLabel B A.wf A.parser
      ((A.suite_iff_all_actual R).mp sat) Γ legal ok
    exact ⟨I,hRed,hΓ,(A.suite_iff_all_actual I).mpr hI⟩
  upper := by
    intro D C' R sat d
    exact finite_pair_upper_preserves_native_actual_marked_saturation C' R A.native.basis.standard
      A.native.basis.extensional A.wf A.parser A.tags A.negTag A.binderTag A.neg_ne_binder A.native.basis.pair
      A.native.basis.ins A.native.basis.coll A.native.basis.sep A.native.basis.union
      ((A.suite_iff_all_actual (C'.expand R)).mp sat) d.indexed (A.test d)
  lower := by
    intro D I sat d
    exact finite_pair_lower_preserves_native_actual_marked_saturation I A.native.basis.standard
      A.native.basis.extensional A.memWF A.wf A.parser A.tags A.negTag A.binderTag A.neg_ne_binder A.native.basis.pair
      A.native.basis.ins A.native.basis.coll A.native.basis.sep A.native.basis.union
      ((A.suite_iff_all_actual I).mp sat) d.indexed (A.test d)

theorem typed_pair_legal
 :
    A.Legal (typedFiniteExpansionPairTheory A.P) :=
  actual_native_typed_finite_pair_seed_legal.{0} A.native.basis.standard A.native.basis.extensional A.memWF
    A.wf A.parser A.tags A.negTag A.binderTag A.neg_ne_binder A.native.basis.pair A.native.basis.ins
    A.native.basis.coll A.native.basis.sep A.native.basis.union

theorem typed_bootstrap_legal

    (sigma : Formula 0) (h : A.Legal {sigma}) :
    A.Legal (bootstrapTypedPairTheory A.P sigma) := by
  obtain ⟨S⟩ := h
  exact actual_native_typed_bootstrap_legal.{0} A.native.basis.standard A.native.basis.extensional A.memWF
    A.wf A.parser A.tags A.negTag A.binderTag A.neg_ne_binder A.native.basis.pair A.native.basis.ins
    A.native.basis.coll A.native.basis.sep A.native.basis.union sigma S

end ActualGammaEnvironment
end InvariantsUniversality.GregoryFragment
