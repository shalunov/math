import IUGregoryActualElementarityRegisterSound

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

namespace OmegaStandard

set_option maxHeartbeats 900000 in
theorem actual_elementarity_register_exists {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ}
    {B : RawBank} {omega unary n original : ℕ} (H : OmegaStandard E nums omega)
    (ext : ∀ a b,(∀ x,rawMem E x a ↔ rawMem E x b)→a=b)
    (rawWF : WellFounded (rawMem E)) (wf : WellFounded B.Depends)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
    (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b) (ins : HasInternalInsert (rawMem E))
    (coll : CollectsBoundedOverTuple (rawMem E)) (sep : SeparatesBoundedPredicates (rawMem E))
    (union : HasInternalUnion (rawMem E))
    (typed : TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) n 0 original)
    (mark : B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) n (original+4)) :
    ∃ v : Fin 36→ℕ,
      v 0=omega ∧ v 1=nums 0 ∧ v 2=nums 1 ∧ v 3=nums 2 ∧ v 4=nums 3 ∧
      v 5=nums 4 ∧ v 6=nums 5 ∧ v 7=nums n ∧ v 9=original ∧
      DeltaFormula.actualElementarityRegisterF.realize (rawMem E) v := by
  let R := rawMem E
  obtain ⟨admitted,hA⟩ := H.actual_typed_marked_witness_exists ext parser rawWF pair ins coll sep union typed mark
  obtain ⟨sumCert,arith⟩ := H.actual_rawNatAddCertificate_exists ext pair ins n n
  obtain ⟨parUpper,hPU⟩ := pair omega (nums n)
  obtain ⟨actualLower,certLower,hLower⟩ := actual_fixed_lower_transport_raw_run H ext pair coll sep union ins parser
    ⟨0,typed,mark⟩ (rawWF.apply original)
  obtain ⟨actualUpper,certUpper,hUpper⟩ := H.actual_upper_bounded_witness_exists ext parser wf
    pair ins coll sep union hPU typed mark
  obtain ⟨leftMap,leftBank,_,leftGraph,leftGraphRead⟩ :=
    H.actual_rawDoubleNamedSlotOmegaGraph_bounded_exists ext pair ins coll sep union true n
  obtain ⟨rightMap,rightBank,_,rightGraph,rightGraphRead⟩ :=
    H.actual_rawDoubleNamedSlotOmegaGraph_bounded_exists ext pair ins coll sep union false n
  obtain ⟨paramLeft,hPL⟩ := pair omega leftMap
  obtain ⟨paramRight,hPR⟩ := pair omega rightMap
  have lowerTyped : FixedLowerTypedMarkedKey E nums B n actualLower := by
    obtain ⟨L,hL⟩ := ActualMarkedFormulaRead.read_native_shift_five.{0}
      H ext parser wf tags hn hb hnb rawWF typed mark hLower
    exact ⟨0,hL ▸ L.typed,hL ▸ L.marked⟩
  have upperTyped : FixedLowerTypedMarkedKey E nums B n actualUpper := by
    obtain ⟨U,hU⟩ := ActualMarkedFormulaRead.read_native_upper.{0}
      H ext parser wf tags hn hb hnb typed mark hPU hUpper
    exact ⟨0,hU ▸ U.typed,hU ▸ U.marked⟩
  obtain ⟨left,lCert,leftRead⟩ := actual_mapped_transport_raw_run H ext pair coll sep union ins parser hPL
    (doubleNamedSlot true n) (doubleNamedOmegaValue true n) (fun d i=>(doubleNamedSlot_val_eq_omegaValue true n d i).symm)
    leftGraph lowerTyped (rawWF.apply actualLower)
  obtain ⟨right,rCert,rightRead⟩ := actual_mapped_transport_raw_run H ext pair coll sep union ins parser hPR
    (doubleNamedSlot false n) (doubleNamedOmegaValue false n) (fun d i=>(doubleNamedSlot_val_eq_omegaValue false n d i).symm)
    rightGraph upperTyped (rawWF.apply actualUpper)
  obtain ⟨guard,gCert,hGuard⟩ := H.actual_finite_graph_pairs_exists ext pair ins n
  obtain ⟨body,iffRoot,ltr,rtl,hLogic⟩ := actual_elementarity_logic_shell pair (nums 1) (nums 3) guard left right
  obtain ⟨root,rows,hClosing⟩ := H.actual_finite_universal_trace ext pair ins (n+n) (nums 1) (nums 2) body
  let v : Fin 36→ℕ := ![omega,nums 0,nums 1,nums 2,nums 3,nums 4,nums 5,nums n,root,original,admitted,
    nums (n+n),nums (n+n+1),sumCert,parUpper,actualLower,certLower,actualUpper,certUpper,leftMap,leftBank,
    paramLeft,left,lCert,rightMap,rightBank,paramRight,right,rCert,guard,gCert,body,iffRoot,ltr,rtl,rows]
  refine ⟨v,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  have sumProof : (DeltaFormula.rawNatAddF 0 7 7 11 13).realize (rawMem E) v :=
    (DeltaFormula.realize_rawNatAddF H ext 0 7 7 11 13 v rfl).mpr
      ⟨⟨(H.2.2 _).mpr ⟨n,rfl⟩,(H.2.2 _).mpr ⟨n,rfl⟩,(H.2.2 _).mpr ⟨n+n,rfl⟩⟩,arith⟩
  have leftAt := (DeltaFormula.realize_rawDoubleNamedSlotOmegaGraphF H ext true 0 7 19 20 v n rfl rfl).mpr
    ((DeltaFormula.realize_rawDoubleNamedSlotOmegaGraphF H ext true 0 1 2 3
      ![omega,nums n,leftMap,leftBank] n rfl rfl).mp leftGraphRead)
  have rightAt := (DeltaFormula.realize_rawDoubleNamedSlotOmegaGraphF H ext false 0 7 24 25 v n rfl rfl).mpr
    ((DeltaFormula.realize_rawDoubleNamedSlotOmegaGraphF H ext false 0 1 2 3
      ![omega,nums n,rightMap,rightBank] n rfl rfl).mp rightGraphRead)
  simp only [DeltaFormula.actualElementarityRegisterF,DeltaFormula.realize,DeltaFormula.realize_atRawFields4,
    DeltaFormula.realize_atRawFields10,DeltaFormula.realize_actualPair,DeltaFormula.realize_actualNumeralSuccessorF,
    DeltaFormula.realize_rawElementarityLogicShellF,DeltaFormula.realize_rawFiniteUniversalTraceF]
  exact ⟨hA,sumProof,H.2.1 (n+n),hPU,hLower,hUpper,leftAt,hPL,leftRead,rightAt,hPR,rightRead,
    hGuard,hLogic,hClosing⟩

end OmegaStandard
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.OmegaStandard.actual_elementarity_register_exists
