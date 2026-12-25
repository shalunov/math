import IUGregoryActualNativeUpperLegalTransport
import IUGregoryActualNativeShiftFiveLegalTransport
import IUGregoryActualFreshMappedWholeRun
import IUGregoryFiniteExpansionPairTheory

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

theorem originalAddressTape_of_normalized {D : Type u} (nums : ℕ→ℕ) (inj : Injective nums)
    (I : RelationTape D) : originalAddressTape nums (addressEqualityTape nums I)=I := by
  funext k l t
  exact propext (addressEqualityTape_at nums inj I (l+1) t)

namespace ActualMarkedFormulaRead

variable {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {omega unary n p out : ℕ}
variable (H : OmegaStandard E nums omega)
variable (ext : ∀ a b,(∀ x,rawMem E x a ↔ rawMem E x b)→a=b)
variable (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
variable (wf : WellFounded B.Depends)
variable (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
variable (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)

include H ext parser wf tags hn hb hnb in
theorem read_native_shift_five
    (rawWF : WellFounded (rawMem E))
    (typed : TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) n 0 p)
    (mark : B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) n (p+4))
    {cert : ℕ} (run : (DeltaFormula.rawRunResultF DeltaFormula.fixedLowerRewriteInstructionF).realize
      (rawMem E) ![omega,p,out,cert]) :
    ∃ A : ActualMarkedFormulaRead.{u} (E:=E) nums B
      ((B.markedSelectedFormula wf nums n p).changeTape (·+5)),A.root=out := by
  let selected := B.markedSelectedFormula wf nums n p
  have fixed := FixedLowerTypedReadback.of_bounded_result H ext parser tags hn hb hnb
    (fixedLower_address_tapes_agree nums H.nat_injective (falseOriginalTape (ULift.{u} Unit)))
    (rawWF.apply p) run 0 typed mark
  refine ⟨⟨out,fixed.1,fixed.2.1,?_⟩,rfl⟩
  intro D I id t
  let U := originalAddressTape nums I
  let A := addressEqualityTape nums U
  let L : RelationTape D := fun k l t=>U k (l+5) t
  let LR := addressEqualityTape nums L
  have lower := FixedLowerTypedReadback.of_bounded_result H ext parser tags hn hb hnb
    (fixedLower_address_tapes_agree nums H.nat_injective U) (rawWF.apply p) run 0 typed mark
  have output1 := B.originalMarkedParserRow_true_iff wf H parser tags hn hb hnb fixed.1 fixed.2.1 I id t
  have output2 := B.originalMarkedParserRow_true_iff wf H parser tags hn hb hnb lower.1 lower.2.1 A
    (fun s=>addressEqualityTape_at nums H.nat_injective U 0 s) t
  rw [show originalAddressTape nums A=U from originalAddressTape_of_normalized nums H.nat_injective U] at output2
  have input := B.originalMarkedParserRow_true_iff wf H parser tags hn hb hnb typed mark LR
    (fun s=>addressEqualityTape_at nums H.nat_injective L 0 s) t
  rw [show originalAddressTape nums LR=L from originalAddressTape_of_normalized nums H.nat_injective L] at input
  exact output1.trans (output2.symm.trans ((lower.2.2 t).trans (input.trans
    (Formula.realize_changeTape L U (·+5) (fun _ _ _=>Iff.rfl) selected t).symm)))

include H ext parser wf tags hn hb hnb in
theorem read_native_upper
    (typed : TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) n 0 p)
    (mark : B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) n (p+4))
    {parameter cert : ℕ} (param : ModelsSetPair (rawMem E) parameter omega (nums n))
    (run : DeltaFormula.upperFormulaWitnessF.realize (rawMem E) ![parameter,p,out,cert]) :
    ∃ A : ActualMarkedFormulaRead.{u} (E:=E) nums B
      (B.markedSelectedFormula wf nums n p).interpretFiniteTape,A.root=out := by
  have fixed := H.actual_upper_bounded_witness_original_tape ext parser wf tags hn hb hnb
    (falseOriginalTape (ULift.{u} Unit)) param typed mark run
  refine ⟨⟨out,fixed.1,fixed.2.1,?_⟩,rfl⟩
  intro D I id t
  let U := originalAddressTape nums I
  have moved := H.actual_upper_bounded_witness_original_tape ext parser wf tags hn hb hnb U param typed mark run
  have output := B.originalMarkedParserRow_true_iff wf H parser tags hn hb hnb fixed.1 fixed.2.1 I id t
  exact output.trans ((moved.2.2 t).trans
    (Formula.realize_interpretFiniteTape_originalTape U (B.markedSelectedFormula wf nums n p) t).symm)

include H ext parser tags hn hb hnb in
theorem read_native_named_rename {target param map cert : ℕ} {f : Formula n}
    (rawWF : WellFounded (rawMem E))
    (P : ActualMarkedFormulaRead.{u} (E:=E) nums B f)
    (slots : ∀ d,Fin (n+d)→Fin (target+d)) (scalar : ℕ→ℕ)
    (slotRead : ∀ d (i : Fin (n+d)),scalar i.val=(slots d i).val)
    (snocLaw : ∀ (D : Type u) d (t : Fin (target+d)→D) a,
      Fin.snoc t a ∘ slots (d+1)=Fin.snoc (t∘slots d) a)
    (hParam : ModelsSetPair (rawMem E) param omega map)
    (hMap : ModelsIndexGraph (rawMem E) nums (fun i=>nums (scalar i)) map)
    (run : (DeltaFormula.rawRunResultF DeltaFormula.freshMappedSyntaxInstructionF).realize
      (rawMem E) ![param,P.root,out,cert]) :
    ∃ A : ActualMarkedFormulaRead.{u} (E:=E) nums B (f.renameSlots (slots 0)),A.root=out := by
  have fixed := actual_mapped_transport_raw_readback H ext parser tags hn hb hnb hParam slots scalar slotRead
    (snocLaw (ULift.{u} Unit)) hMap (rawWF.apply P.root) (falseOriginalTape (ULift.{u} Unit)) run 0 P.typed P.marked
  refine ⟨⟨out,fixed.1,fixed.2.1,?_⟩,rfl⟩
  intro D I id t
  have renamed := actual_mapped_transport_raw_readback H ext parser tags hn hb hnb hParam slots scalar slotRead
    (snocLaw D) hMap (rawWF.apply P.root) I run 0 P.typed P.marked
  exact (renamed.2.2 t).trans ((P.truth D I id (t∘slots 0)).trans
    (f.realize_renameSlots (originalAddressTape nums I) (slots 0) t).symm)

end ActualMarkedFormulaRead
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.ActualMarkedFormulaRead.read_native_shift_five
#print axioms InvariantsUniversality.GregoryFragment.ActualMarkedFormulaRead.read_native_upper
#print axioms InvariantsUniversality.GregoryFragment.ActualMarkedFormulaRead.read_native_named_rename
