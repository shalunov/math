import IUGregoryActualUpperWholeBoundedWitness
import IUGregoryActualLegalSameWidthTransport
import IUGregoryActualTypedOriginalReadback
import IUGregoryFiniteCodecArbitraryOriginalTape

open Set Function
open scoped Classical
universe u

namespace InvariantsUniversality.GregoryFragment

namespace OmegaStandard

theorem actual_upper_bounded_witness_original_tape
    {D : Type u} {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {omega unary n root out parameter witness : ℕ}
    (H : OmegaStandard E nums omega)
    (ext : ∀ a b,(∀ x,rawMem E x a ↔ rawMem E x b)→a=b)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (wf : WellFounded B.Depends)
    (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
    (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
    (U : RelationTape D)
    (param : ModelsSetPair (rawMem E) parameter omega (nums n))
    (typed : TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) n 0 root)
    (mark : B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) n (root+4))
    (read : DeltaFormula.upperFormulaWitnessF.realize (rawMem E) ![parameter,root,out,witness]) :
    TypedDirectSetCode (E:=E) nums (nums 0) (nums 1) (nums 2) (nums 3) n 0 out ∧
    B.UsesOnlySymbols (RawBank.OriginalNumeralSymbol nums) n (out+4) ∧
    ∀ t : Fin n→D,(B.markedSelectedFormula wf nums n out).realize U t ↔
      (B.markedSelectedFormula wf nums n root).realize (FiniteTapeCodec.readOriginalTape U).interpret t := by
  let C := (FiniteTapeCodec.readOriginalTape U).interpret
  let lower := addressEqualityTape nums C
  let upper := addressEqualityTape nums U
  have eqLow : ∀ s : Fin 2→D,lower 2 (nums 0) s ↔ s 0=s 1 :=
    fun s=>addressEqualityTape_at nums H.nat_injective C 0 s
  have eqUp : ∀ s : Fin 2→D,upper 2 (nums 0) s ↔ s 0=s 1 :=
    fun s=>addressEqualityTape_at nums H.nat_injective U 0 s
  have original (S : RelationTape D) : originalAddressTape nums (addressEqualityTape nums S)=S := by
    funext k l t
    exact propext (addressEqualityTape_at nums H.nat_injective S (l+1) t)
  have atoms : ActualUpperAtomAgreement nums lower upper := by
    intro width k l args t
    rw [show originalAddressTape nums upper=U from original U]
    exact (Formula.realize_codeRelationAt_originalTape U k l args t).trans
      (addressEqualityTape_at nums H.nat_injective C (l+1) (t ∘ args)).symm
  obtain ⟨moved,movedMarked,meaning⟩ :=
    H.actual_upper_bounded_witness_sound ext parser wf tags hn hb hnb eqLow eqUp atoms param typed mark read
  refine ⟨moved,movedMarked,fun t=>?_⟩
  have readOld := B.originalMarkedParserRow_true_iff wf H parser tags hn hb hnb typed mark lower eqLow t
  have readNew := B.originalMarkedParserRow_true_iff wf H parser tags hn hb hnb moved movedMarked upper eqUp t
  rw [show originalAddressTape nums lower=C from original C] at readOld
  rw [show originalAddressTape nums upper=U from original U] at readNew
  exact readNew.symm.trans ((meaning t).trans readOld)

end OmegaStandard

namespace ActualOriginalAdmittedTheory

/-- The full outer four-predicate interpretation of a represented
Legal theory is again genuine one-width Legal, on arbitrary
original tapes, including stray off-arity rows. -/
theorem native_interpret_finite_tape_legal
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {B : RawBank} {omega unary n : ℕ} {Γ : Set (Formula n)}
    (A : ActualOriginalAdmittedTheory.{u} (E:=E) nums B n Γ)
    (H : OmegaStandard E nums omega)
    (ext : ∀ a b,(∀ x,rawMem E x a ↔ rawMem E x b)→a=b)
    (wf : WellFounded B.Depends)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
    (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b) (ins : HasInternalInsert (rawMem E))
    (coll : CollectsBoundedOverTuple (rawMem E)) (sep : SeparatesBoundedPredicates (rawMem E))
    (union : HasInternalUnion (rawMem E)) :
    Nonempty (ActualOriginalAdmittedTheory.{u} (E:=E) nums B n (Formula.interpretFiniteTape '' Γ)) := by
  let translate (D : Type u) (S : RelationTape D) := (FiniteTapeCodec.readOriginalTape S).interpret
  have meaning (D : Type u) (S : RelationTape D) (t : Fin n→D) :
      theoryRealizes (Formula.interpretFiniteTape '' Γ) S t ↔ theoryRealizes Γ (translate D S) t := by
    constructor
    · intro all p hp
      exact (Formula.realize_interpretFiniteTape_originalTape S p t).mp (all _ ⟨p,hp,rfl⟩)
    · rintro all p ⟨q,hq,rfl⟩
      exact (Formula.realize_interpretFiniteTape_originalTape S q t).mpr (all q hq)
  obtain ⟨parameter,hParam⟩ := pair omega (nums n)
  refine A.move_same_width_semantics wf parser H tags hn hb hnb pair
    DeltaFormula.upperFormulaWitnessF parameter translate meaning ?_ ?_
  · intro p y z h
    obtain ⟨typed,marked⟩ := A.typedMarked p y z h
    exact H.actual_upper_bounded_witness_exists ext parser wf pair ins coll sep union hParam typed marked
  · intro p y z out cert hSource hRun
    obtain ⟨typed,marked⟩ := A.typedMarked p y z hSource
    have hStructure := H.actual_upper_bounded_witness_original_tape ext parser wf tags hn hb hnb
      (fun _ _ _=>False : RelationTape (ULift.{u} Unit)) hParam typed marked hRun
    exact ⟨hStructure.1,hStructure.2.1,fun D S=>(
      H.actual_upper_bounded_witness_original_tape ext parser wf tags hn hb hnb S hParam typed marked hRun).2.2⟩

end ActualOriginalAdmittedTheory
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.OmegaStandard.actual_upper_bounded_witness_original_tape
#print axioms InvariantsUniversality.GregoryFragment.ActualOriginalAdmittedTheory.native_interpret_finite_tape_legal
