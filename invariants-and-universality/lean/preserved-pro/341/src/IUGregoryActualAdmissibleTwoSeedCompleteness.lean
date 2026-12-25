import IUGregoryActualAdmissibleTwoSeedFrame

open Set Function
open scoped Classical

namespace InvariantsUniversality.GregoryFragment.AdmissibleHenkin
namespace ActualTwoSeedProofFrame

variable {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {n m : ℕ}
variable {Γ : Set (Formula n)} {Target : Set (Formula m)}
variable {A : ActualOriginalAdmittedTheory.{0} (E:=E) nums B n Γ}
variable {T : ActualOriginalAdmittedTheory.{0} (E:=E) nums B m Target}
variable {base : Fin n→ℕ} {target : Fin m→ℕ} {omega unary : ℕ}
variable (F : ActualTwoSeedProofFrame A T base target omega)

def TypedMarkedSite (r : SignedRawSite) : Prop :=
  TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) r.2.1 0 r.2.2.1 ∧
    B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) r.2.1 (r.2.2.1+4)

/-- Admissible completeness on one finite prescribed frontier. If
there is no bounded refutation, the actual countable fair branch,
its named equality quotient, and typed truth induction give one
real model of both actual seeds and the entire initial frontier.
No semantic consistency predicate is used to drive the scheduler. -/
theorem countermodel_of_no_checked_proof
    (H : OmegaStandard E nums omega) (wf : WellFounded B.Depends)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
    (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
    (ext : ∀ a b,(∀ z,rawMem E z a↔rawMem E z b)→a=b)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    (ins : HasInternalInsert (rawMem E)) (coll : CollectsBoundedOverTuple (rawMem E))
    (sep : SeparatesBoundedPredicates (rawMem E)) (union : HasInternalUnion (rawMem E))
    (start : Finset SignedRawSite)
    (typed : ∀ r∈start,TypedMarkedSite (E:=E) (nums:=nums) (B:=B) r)
    (openStart : ¬CertifiedRawFrontier F.codec F.rule start) :
    ∃ (D : Type) (I : RelationTape D) (names : ℕ→D),
      NamedTwoSeedHolds I Γ Target base target names ∧
      ∀ r∈start,RawSignedRowHolds (rawMem E) (nums 1) (nums 0)
        (B.rawNamedOccurrenceValue (E:=E) (nums:=nums) wf I names) (F.codec.row r) := by
  classical
  have sign : nums 1≠nums 0 := fun eq=>Nat.succ_ne_zero 0 (H.nat_injective eq)
  let C := F.codec
  let q := DeltaFormula.rawAdmissibleTwoSeedRuleF A.q T.q
  have arm := F.actual_logic_arms
  have mono := certifiedFrontier_monotone_of_weakening H C pair ins union F.rule arm.structural
  have logic := actual_rawLogicalAgenda_respects_closure H C ext pair ins coll sep union
    q F.parameters F.exactSupport arm
  have baseRules := actual_seed_request_respects_closure H C ext pair ins union F.rule
    arm.structural A base F.basePacket F.actual_accept_base
  have targetRules := actual_seed_request_respects_closure H C ext pair ins union F.rule
    arm.structural T target F.targetPacket F.actual_accept_target
  obtain ⟨S,held,logical,opened,positiveBase,positiveTarget⟩ :=
    actual_two_seed_fair_branch A T base target (CertifiedRawFrontier C F.rule) mono
      logic baseRules targetRules (fun t _=>arm.close_doubly_signed H C pair ins union t) start openStart
  obtain ⟨probes⟩ := ActualNamedAtomProbes.actual_exists H pair ins
  let atoms := rawBranchAtoms_of_open_frontier H C ext pair ins union F.rule
    F.actual_accept_atomic S logical opened probes
  let M := logical.namedDiagram atoms
  have bHeld := M.realizes_admitted_seed H wf parser tags hn hb hnb A base positiveBase
  have tHeld := M.realizes_admitted_seed H wf parser tags hn hb hnb T target positiveTarget
  refine ⟨M.Carrier,M.tape,M.name,⟨bHeld,tHeld⟩,?_⟩
  intro r hr
  obtain ⟨typeRoot,mark⟩ := typed r hr
  have literal := M.marked_root_true_iff H B wf parser typeRoot mark r.2.2.2
  have rowH := C.signed_row_value_at_same_tuple H sign B wf M.tape M.name r
  apply rowH.mpr
  obtain ⟨signOf,nw,root,t⟩ := r
  cases signOf
  · have no : HasRawSign S false root t := held hr
    have notYes := (logical.negated_yes_iff_no t).mpr no
    exact fun yes=>notYes (literal.mp yes)
  · have yes : HasRawSign S true root t := held hr
    exact literal.mpr yes

/-- If there is no same-model interpretation of the initial
frontier and the two actual inputs, the complete bounded program
has a real refutation certificate of that very frontier. -/
theorem actual_checked_proof_of_pointwise_inconsistency
    (H : OmegaStandard E nums omega) (wf : WellFounded B.Depends)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
    (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
    (ext : ∀ a b,(∀ z,rawMem E z a↔rawMem E z b)→a=b)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    (ins : HasInternalInsert (rawMem E)) (coll : CollectsBoundedOverTuple (rawMem E))
    (sep : SeparatesBoundedPredicates (rawMem E)) (union : HasInternalUnion (rawMem E))
    (start : Finset SignedRawSite)
    (typed : ∀ r∈start,TypedMarkedSite (E:=E) (nums:=nums) (B:=B) r)
    (inconsistent : ∀ (D : Type) (I : RelationTape D) (names : ℕ→D),
      NamedTwoSeedHolds I Γ Target base target names →
      (∀ r∈start,RawSignedRowHolds (rawMem E) (nums 1) (nums 0)
        (B.rawNamedOccurrenceValue (E:=E) (nums:=nums) wf I names) (F.codec.row r))→False) :
    ∃ ctx cert,RawFiniteFrontier (E:=E) F.codec.row start ctx ∧
      (DeltaFormula.rawTwoSeedProofF A.q T.q).realize (rawMem E) (Fin.append F.parameters ![ctx,cert]) := by
  have proved : CertifiedRawFrontier F.codec F.rule start := by
    by_contra no
    obtain ⟨D,I,names,seeds,held⟩ := F.countermodel_of_no_checked_proof
      H wf parser tags hn hb hnb ext pair ins coll sep union start typed no
    exact inconsistent D I names seeds held
  obtain ⟨ctx,cert,hCtx,accepted⟩ := proved
  exact ⟨ctx,cert,hCtx,
    (DeltaFormula.realize_rawTwoSeedProofF (rawMem E) A.q T.q F.parameters ctx cert).mpr accepted⟩

end ActualTwoSeedProofFrame
end AdmissibleHenkin
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.AdmissibleHenkin.ActualTwoSeedProofFrame.countermodel_of_no_checked_proof
#print axioms InvariantsUniversality.GregoryFragment.AdmissibleHenkin.ActualTwoSeedProofFrame.actual_checked_proof_of_pointwise_inconsistency
