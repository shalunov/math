import IUGregoryActualAdmissibleNamedAtomicRead

open Function
universe atomD

namespace InvariantsUniversality.GregoryFragment

def RawNamedAtomProjection {D : Type atomD} (R : D→D→Prop)
    (omega zero two packet label arity input value : D) : Prop :=
  ∃ root args width names,ModelsSetPair R packet root args ∧ ModelsSetPair R args width names ∧
    R width omega ∧ RawNamedAssignmentGraph R width omega names ∧
    RawTypedMarkedAtom R omega zero two width root ∧
    RawAtomFrame R root zero label arity input ∧
    RawNamedTupleComposition R omega width arity input names value

namespace DeltaFormula

def rawNamedAtomProjectionInnerF {n : ℕ}
    (omega zero two root args label arity input value : Fin n) : DeltaFormula n :=
  bindActualPair args fun up width names =>
    (DeltaFormula.mem width (up omega)).and
      ((rawNamedAssignmentGraphF width (up omega) names).and
        ((rawTypedMarkedAtomF (up omega) (up zero) (up two) width (up root)).and
          ((rawAtomFrameF (up root) (up zero) (up label) (up arity) (up input)).and
            (rawNamedTupleCompositionF (up omega) width (up arity) (up input) names (up value)))))

theorem realize_rawNamedAtomProjectionInnerF {D : Type atomD} (R : D→D→Prop)
    {n : ℕ} (omega zero two root args label arity input value : Fin n) (v : Fin n→D) :
    (rawNamedAtomProjectionInnerF omega zero two root args label arity input value).realize R v ↔
      ∃ width names,ModelsSetPair R (v args) width names ∧
        R width (v omega) ∧ RawNamedAssignmentGraph R width (v omega) names ∧
        RawTypedMarkedAtom R (v omega) (v zero) (v two) width (v root) ∧
        RawAtomFrame R (v root) (v zero) (v label) (v arity) (v input) ∧
        RawNamedTupleComposition R (v omega) width (v arity) (v input) names (v value) := by
  unfold rawNamedAtomProjectionInnerF
  refine realize_bindActualPair_of_exactRead R _ _ _ _ ?_
  intro a width b names
  simp only [DeltaFormula.realize,realize_rawNamedAssignmentGraphF,realize_rawTypedMarkedAtomF,
    realize_rawAtomFrameF,realize_rawNamedTupleCompositionF,Fin.snoc_castSucc,Fin.snoc_last]

def rawNamedAtomProjectionF {n : ℕ}
    (omega zero two packet label arity input value : Fin n) : DeltaFormula n :=
  bindActualPair packet fun up root args =>
    rawNamedAtomProjectionInnerF (up omega) (up zero) (up two) root args
      (up label) (up arity) (up input) (up value)

theorem realize_rawNamedAtomProjectionF {D : Type atomD} (R : D→D→Prop)
    {n : ℕ} (omega zero two packet label arity input value : Fin n) (v : Fin n→D) :
    (rawNamedAtomProjectionF omega zero two packet label arity input value).realize R v ↔
      RawNamedAtomProjection R (v omega) (v zero) (v two) (v packet) (v label) (v arity)
        (v input) (v value) := by
  unfold rawNamedAtomProjectionF
  have read : (bindActualPair packet (fun up root args=>
    rawNamedAtomProjectionInnerF (up omega) (up zero) (up two) root args
      (up label) (up arity) (up input) (up value))).realize R v ↔
      ∃ root args,ModelsSetPair R (v packet) root args ∧
        ∃ width names,ModelsSetPair R args width names ∧
          R width (v omega) ∧ RawNamedAssignmentGraph R width (v omega) names ∧
          RawTypedMarkedAtom R (v omega) (v zero) (v two) width root ∧
          RawAtomFrame R root (v zero) (v label) (v arity) (v input) ∧
          RawNamedTupleComposition R (v omega) width (v arity) (v input) names (v value) := by
    refine realize_bindActualPair_of_exactRead R _ _ _ _ ?_
    intro a root b args
    simp only [realize_rawNamedAtomProjectionInnerF,Fin.snoc_castSucc,Fin.snoc_last]
  rw [read]
  constructor
  · rintro ⟨root,args,hp,width,names,ha,hw,hn,ht,hframe,hMerge⟩
    exact ⟨root,args,width,names,hp,ha,hw,hn,ht,hframe,hMerge⟩
  · rintro ⟨root,args,width,names,hp,ha,hw,hn,ht,hframe,hMerge⟩
    exact ⟨root,args,hp,width,names,ha,hw,hn,ht,hframe,hMerge⟩

end DeltaFormula
namespace RawBank

/-- Two different occurrences with equal checked named atom keys
have exactly the same truth in every provisional model. Equality
and relation valuations remain separate. -/
theorem namedAtomProjection_value_exact
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ}
    (H : OmegaStandard E nums omega) (B : RawBank) (wf : WellFounded B.Depends)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    {D : Type atomD} (I : RelationTape D) (name : ℕ→D)
    {packet label arity input value : ℕ}
    (check : RawNamedAtomProjection (rawMem E) omega (nums 0) (nums 2) packet label arity input value) :
    B.rawNamedOccurrenceValue (E:=E) (nums:=nums) wf I name packet ↔
      RawNamedAtomKeyValue (E:=E) (nums:=nums) I name label arity value := by
  obtain ⟨root,args,width,names,hP,hA,hW,hGraph,hTyped,hFrame,composed⟩ := check
  obtain ⟨n,rfl⟩ := (H.2.2 width).mp hW
  obtain ⟨t,readGraph⟩ := H.rawNamedAssignmentGraph_exact.mp hGraph
  obtain ⟨k,l,e,typed,hSymbol⟩ := H.actual_typed_marked_atom_extract hTyped
  obtain ⟨ag,frame,slotGraph⟩ := typed
  have stamp : TypedRawAtomTape (E:=E) nums root (nums 0) l e := ⟨ag,frame,slotGraph⟩
  obtain ⟨_,labelEq,arityEq,inputEq⟩ := hFrame.fields_unique frame
  subst label
  subst arity
  subst input
  have target := (H.actual_namedTupleComposition_exact e t slotGraph readGraph).mp composed
  rcases hSymbol with ⟨j,rfl⟩|⟨rfl,rfl⟩
  · exact (B.rawNamedOrdinaryAtomValue H wf parser I name t e j hP hA readGraph stamp).trans
      (H.namedAtomKeyValue_at_ordinary I name (fun i=>t (e i)) target).symm
  · exact (B.rawNamedEqualityAtomValue H wf parser I name t e hP hA readGraph stamp).trans
      (H.namedAtomKeyValue_at_equality I name (fun i=>t (e i)) target).symm

end RawBank
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_rawNamedAtomProjectionF
#print axioms InvariantsUniversality.GregoryFragment.RawBank.namedAtomProjection_value_exact
