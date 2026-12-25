import IUGregoryActualUpperLocalSound
import IUGregoryActualCommonSaturationTransport

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

namespace DeltaFormula

/-- One bounded native certificate of the whole upper tree. The
fixed parameter is only (omega, literal free width), and its key
uses the real input root at that width. -/
def upperFormulaWitnessF : DeltaFormula 4 :=
  bindActualPair 0 (fun a om width=>bindActualPair (a 3) (fun b key cert=>
    (actualPair key ((b ∘ a) 1) (b width)).and
      (rawRunProofPacketF actualUpperRewriteInstructionF (b om) key ((b ∘ a) 2) cert)))

theorem realize_upperFormulaWitnessF {D : Type u} (R : D→D→Prop)
    {packet omega width root out witness : D} (hPacket : ModelsSetPair R packet omega width) :
    upperFormulaWitnessF.realize R ![packet,root,out,witness] ↔
      ∃ key cert,ModelsSetPair R witness key cert ∧ ModelsSetPair R key root width ∧
        ∃ bank rows,ModelsSetPair R cert bank rows ∧
          RawRunChart R actualUpperRewriteInstructionF omega bank rows ∧ RawRunValue R rows key out := by
  unfold upperFormulaWitnessF
  refine (realize_bindActualPair_of_exactRead R _ _ _ (fun om w=>
    ∃ key cert,ModelsSetPair R witness key cert ∧ ModelsSetPair R key root w ∧
      ∃ bank rows,ModelsSetPair R cert bank rows ∧
        RawRunChart R actualUpperRewriteInstructionF om bank rows ∧ RawRunValue R rows key out) ?_).trans ?_
  · intro s om r w
    refine (realize_bindActualPair_of_exactRead R _ _ _ (fun key cert=>ModelsSetPair R key root w ∧ ∃ bank rows,ModelsSetPair R cert bank rows ∧ RawRunChart R actualUpperRewriteInstructionF om bank rows ∧ RawRunValue R rows key out) ?_).trans ?_
    · intros
      simp only [DeltaFormula.realize,realize_actualPair,realize_rawRunProofPacketF,Fin.snoc_castSucc,
        Fin.snoc_last,Function.comp_apply] <;> rfl
    · simp only [Fin.snoc_castSucc] <;> rfl
  · constructor
    · rintro ⟨om,w,hP,more⟩
      obtain ⟨rfl,rfl⟩ := hPacket.components_unique hP
      exact more
    · intro more
      exact ⟨omega,width,hPacket,more⟩

end DeltaFormula

namespace ActualUpperTypedReadback

theorem of_closed_actual_chart {D : Type u} {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank}
    {omega unary key root n out bank rows : ℕ} (H : OmegaStandard E nums omega)
    (ext : ∀ a b,(∀ x,rawMem E x a ↔ rawMem E x b)→a=b)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
    (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
    {I J : RelationTape D} (idI : ∀ s : Fin 2→D,I 2 (nums 0) s ↔ s 0=s 1)
    (idJ : ∀ s : Fin 2→D,J 2 (nums 0) s ↔ s 0=s 1) (atoms : ActualUpperAtomAgreement nums I J)
    (loc : ModelsSetPair (rawMem E) key root (nums n))
    (acc : Acc (DirectPhysicalChild (rawMem E) (nums 1) (nums 2) (nums 3)) root)
    (chart : RawRunChart (rawMem E) DeltaFormula.actualUpperRewriteInstructionF omega bank rows)
    (row : RawRunValue (rawMem E) rows key out) : ActualUpperTypedReadback E nums B I J key out := by
  let R := rawMem E
  let q := DeltaFormula.actualUpperRewriteInstructionF
  let down := FreshPhysicalKeyChild R (nums 1) (nums 2) (nums 3)
  have ac : Acc down key := ActualUpperTypedKey.fresh_key_accessible_of_physical_child
    (nums 1) (nums 2) (nums 3) acc key (nums n) loc
  refine actual_bounded_run_sound_of_accessible_keys R q omega down
    (ActualUpperTypedReadback E nums B I J) ?_ ?_ ac bank rows chart out row
  · intro x c g y w h
    exact ((DeltaFormula.realize_actualUpperRewriteInstructionF H ext x c g y w).mp h).dependencies
  · intro x c g y w h over below
    exact local_sound H ext parser tags hn hb hnb idI idJ atoms
      ((DeltaFormula.realize_actualUpperRewriteInstructionF H ext x c g y w).mp h) over below

end ActualUpperTypedReadback

namespace OmegaStandard

variable {D : Type u} {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {omega unary n root out parameter witness : ℕ}
variable (H : OmegaStandard E nums omega)
variable (ext : ∀ a b,(∀ x,rawMem E x a ↔ rawMem E x b)→a=b)
variable (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
variable (wf : WellFounded B.Depends)
variable (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
variable (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)

include H ext parser wf in
theorem actual_upper_bounded_witness_exists
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b) (ins : HasInternalInsert (rawMem E))
    (coll : CollectsBoundedOverTuple (rawMem E)) (sep : SeparatesBoundedPredicates (rawMem E))
    (union : HasInternalUnion (rawMem E)) (param : ModelsSetPair (rawMem E) parameter omega (nums n))
    (typed : TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) n 0 root)
    (mark : B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) n (root+4)) :
    ∃ out witness,DeltaFormula.upperFormulaWitnessF.realize (rawMem E) ![parameter,root,out,witness] := by
  obtain ⟨k,hKey⟩ := pair root (nums n)
  obtain ⟨out,cert,bank,rows,hChartP,hChart,hValue⟩ :=
    ActualUpperTypedKey.actual_exists H ext parser pair ins coll sep union wf hKey typed mark
  obtain ⟨witness,hWitness⟩ := pair k cert
  exact ⟨out,witness,(DeltaFormula.realize_upperFormulaWitnessF (rawMem E) param).mpr
    ⟨k,cert,hWitness,hKey,bank,rows,hChartP,hChart,hValue⟩⟩

include H ext parser wf tags hn hb hnb in
theorem actual_upper_bounded_witness_sound
    {I J : RelationTape D} (idI : ∀ s : Fin 2→D,I 2 (nums 0) s ↔ s 0=s 1)
    (idJ : ∀ s : Fin 2→D,J 2 (nums 0) s ↔ s 0=s 1)
    (atoms : ActualUpperAtomAgreement nums I J)
    (param : ModelsSetPair (rawMem E) parameter omega (nums n))
    (typed : TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) n 0 root)
    (mark : B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) n (root+4))
    (read : DeltaFormula.upperFormulaWitnessF.realize (rawMem E) ![parameter,root,out,witness]) :
    TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) n 0 out ∧
    B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) n (out+4) ∧
    ∀ t : Fin n→D,OriginalPhysicalTrue (E:=E) nums n J 0 out t ↔ OriginalPhysicalTrue (E:=E) nums n I 0 root t := by
  obtain ⟨key,cert,_,hKey,bank,rows,_,chart,row⟩ := (DeltaFormula.realize_upperFormulaWitnessF (rawMem E) param).mp read
  have acc := RawBank.typed_physical_formula_child_accessible H parser wf typed
  exact ActualUpperTypedReadback.of_closed_actual_chart H ext parser tags hn hb hnb idI idJ atoms
    hKey acc chart row n root hKey typed mark

end OmegaStandard
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_upperFormulaWitnessF
#print axioms InvariantsUniversality.GregoryFragment.OmegaStandard.actual_upper_bounded_witness_sound
#print axioms InvariantsUniversality.GregoryFragment.OmegaStandard.actual_upper_bounded_witness_exists
