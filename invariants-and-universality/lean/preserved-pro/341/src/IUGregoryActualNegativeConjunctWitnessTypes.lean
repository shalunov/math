import IUGregoryActualMarkedConjunctionChildren
import IUGregoryActualFreshMappedWholeRun
import IUGregoryActualTaggedCanonicalMarkedSuite
import Mathlib.Tactic.FinCases

open Set Function

namespace InvariantsUniversality.GregoryFragment
namespace DeltaFormula

/-- One actual child address is given by the index itself. Build
its literal negation, then use the already fixed actual map for
one trailing unused name. Both bounded witnesses are physical. -/
def actualNegativeConjunctF : DeltaFormula 5 :=
  bindActualPair 1 fun up neg run =>
    (actualPair (up 3) neg (up 0)).and
      ((rawRunResultF freshMappedSyntaxInstructionF).relabelSlots ![run,up 3,up 2,up 4])

theorem realize_actualNegativeConjunctF
    {D : Type} (R : D→D→Prop) (i param out noBody chart neg run : D)
    (hParam : ModelsSetPair R param neg run) :
    actualNegativeConjunctF.realize R ![i,param,out,noBody,chart] ↔
      ModelsSetPair R noBody neg i ∧
      (rawRunResultF freshMappedSyntaxInstructionF).realize R ![run,noBody,out,chart] := by
  let v : Fin 5→D := ![i,param,out,noBody,chart]
  have read : actualNegativeConjunctF.realize R v ↔
      ∃ a b,ModelsSetPair R param a b ∧ ModelsSetPair R noBody a i ∧
        (rawRunResultF freshMappedSyntaxInstructionF).realize R ![b,noBody,out,chart] := by
    unfold actualNegativeConjunctF
    refine realize_bindActualPair_of_exactRead R _ _ _ _ ?_
    intro s a t b
    rw [DeltaFormula.realize,realize_actualPair,realize_relabelSlots]
    have slots : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) a) t) b ∘
        (![Fin.last 8,3,2,4] : Fin 4→Fin 9) = ![b,noBody,out,chart] := by
      funext j
      fin_cases j <;> rfl
    exact and_congr_right' (iff_of_eq (congrArg (fun xs : Fin 4→D => (rawRunResultF freshMappedSyntaxInstructionF).realize R xs) slots))
  change actualNegativeConjunctF.realize R v ↔ _
  rw [read]
  constructor
  · rintro ⟨a,b,hab,hA,hB⟩
    obtain ⟨ea,eb⟩ := hab.components_unique hParam
    exact ⟨ea ▸ hA,eb ▸ hB⟩
  · exact fun h=>⟨neg,run,hParam,h⟩

end DeltaFormula
namespace RawBank

/-- Every admitted index is one actual child of the literal parser
conjunction. Each whole target type is precisely that child's
failure in meaning, read at the old tuple; the trailing coordinate
is irrelevant, and every index has an actual typed root witness. -/
theorem ActualMarkedConjunctionChildren.actual_negative_witness_types
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {omega unary n : ℕ} {ps : ℕ→Formula n}
    {wf : WellFounded B.Depends}
    (C : ActualMarkedConjunctionChildren.{0} (E:=E) (nums:=nums) wf ps)
    (H : OmegaStandard E nums omega) (rawWF : WellFounded (rawMem E))
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
    (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
    (ext : ∀ a b,(∀ z,rawMem E z a↔rawMem E z b)→a=b)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    (coll : CollectsBoundedOverTuple (rawMem E)) (sep : SeparatesBoundedPredicates (rawMem E))
    (union : HasInternalUnion (rawMem E)) (ins : HasInternalInsert (rawMem E)) :
    ∃ (T : ActualOriginalIndexedTheory (E:=E) nums B (n+1) C.members)
      (Q : RawBank.OriginalTaggedTestRead.{0} (E:=E) B wf nums
        (B.originalMarkedSubformulaFragment wf parser H.nat_injective) n C.members T.typeRoots),
      ∀ i,∃ q∈Q.Q.types i,∀ (X : Type) (I : RelationTape X) (s : Fin (n+1)→X),
        (theoryRealizes (Q.Q.types i) I s ↔ ¬(ps i.val).realize I (s ∘ Fin.castSucc)) ∧
        (q.realize I s ↔ ¬(ps i.val).realize I (s ∘ Fin.castSucc)) := by
  let R := rawMem E
  obtain ⟨run,map,hRun,hMap⟩ := H.actual_fresh_transport_parameter ext pair coll sep n
  obtain ⟨param,hParam⟩ := pair (nums 1) run
  have read (i out noBody chart : ℕ) :=
    DeltaFormula.realize_actualNegativeConjunctF R i param out noBody chart (nums 1) run hParam
  have slot : insertFreshArgumentSlot n 0=(Fin.castSucc : Fin n→Fin (n+1)) := by
    funext a
    apply Fin.ext
    rw [insertFreshArgumentSlot_val, ite_eq_left (show a.val<n from a.isLt)]
    rfl
  have exactRead (i : {a : ℕ // R a C.members}) (out noBody chart : ℕ)
      (h : DeltaFormula.actualNegativeConjunctF.realize R ![i.val,param,out,noBody,chart]) (X : Type)
      (I : RelationTape X) :
      (TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) (n+1) 0 out ∧
        B.UsesOnlySymbols (OriginalNumeralSymbol nums) (n+1) (out+4)) ∧
      ∀ s : Fin (n+1)→X,
        (B.markedSelectedFormula wf nums (n+1) out).realize I s ↔ ¬(ps i.val).realize I (s ∘ Fin.castSucc) := by
    let raw := addressEqualityTape nums I
    have id (t : Fin 2→X) : raw 2 (nums 0) t ↔ t 0=t 1 :=
      addressEqualityTape_at nums H.nat_injective I 0 t
    have opened : originalAddressTape nums raw=I := by
      funext k l t
      exact propext (addressEqualityTape_at nums H.nat_injective I (l+1) t)
    obtain ⟨negative,result⟩ := (read i.val out noBody chart).mp h
    obtain ⟨tk,mk⟩ := C.typed i.val i.property
    obtain ⟨tn,mn,rn⟩ := B.marked_negation_at_formed_pair.{0} wf parser negative tk mk
    obtain ⟨new,mn',shift⟩ := actual_fresh_transport_raw_readback
      H ext parser tags hn hb hnb hRun hMap (rawWF.apply noBody) raw result 0 tn mn
    refine ⟨⟨new,mn'⟩,?_⟩
    intro s
    have pOrig := B.originalMarkedParserRow_true_iff wf H parser tags hn hb hnb tn mn raw id (s ∘ Fin.castSucc)
    have pNew := B.originalMarkedParserRow_true_iff wf H parser tags hn hb hnb new mn' raw id s
    rw [opened] at pOrig pNew
    have same := shift s
    rw [slot] at same
    rw [← C.child i.val i.property,← rn X I (s ∘ Fin.castSucc)]
    exact pNew.symm.trans (same.trans pOrig)
  let T : ActualOriginalIndexedTheory (E:=E) nums B (n+1) C.members := {
    typeParam := param
    q := DeltaFormula.actualNegativeConjunctF
    typedMarked := fun i hi out y z h=>(exactRead ⟨i,hi⟩ out y z h Unit (fun _ _ _=>False)).1
  }
  obtain ⟨Q⟩ := B.original_tagged_test_in_canonical_marked_fragment.{0} wf parser H tags hn hb hnb pair sep union T
  refine ⟨T,Q,?_⟩
  intro i
  obtain ⟨neg,hNeg⟩ := pair (nums 1) i.val
  obtain ⟨tk,mk⟩ := C.typed i.val i.property
  have nTyped := B.marked_negation_at_formed_pair.{0} wf parser hNeg tk mk
  obtain ⟨out,chart,hChart⟩ := actual_fresh_transport_raw_run H ext pair coll sep union ins parser
    hRun hMap ⟨0,nTyped.1,nTyped.2.1⟩ (rawWF.apply neg)
  have hRoot := (read i.val out neg chart).mpr ⟨hNeg,hChart⟩
  let q := B.markedSelectedFormula wf nums (n+1) out
  have hQ : q∈Q.Q.types i := by
    rw [Q.types_exact]
    exact ⟨out,⟨neg,chart,hRoot⟩,rfl⟩
  refine ⟨q,hQ,?_⟩
  intro X I t
  have eq := (exactRead i out neg chart hRoot X I).2 t
  refine ⟨?_,eq⟩
  constructor
  · intro all
    exact eq.mp (all q hQ)
  · intro no f hf
    rw [Q.types_exact] at hf
    obtain ⟨r,⟨y,z,h⟩,rfl⟩ := hf
    exact ((exactRead i r y z h X I).2 t).mpr no

end RawBank
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.RawBank.ActualMarkedConjunctionChildren.actual_negative_witness_types
