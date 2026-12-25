import IUGregoryActualCommonSaturationTransport
import IUGregoryActualNativeFixedLowerRunSound
import IUGregoryActualTypedOriginalReadback
import IUGregoryFinitePairSeed
import IUGregoryConditionalAdmissibleExpansion

open Set Function
open scoped Classical
namespace InvariantsUniversality.GregoryFragment

/-- The native bounded fixed-five program supplies both directions
of the lower-transfer packet. No preselected relation-shift plan
or external moved formula family is needed. -/
theorem finite_pair_lower_preserves_native_actual_marked_saturation
    {D : Type} (big : RelationTape D)
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega unary : ℕ} {B : RawBank}
    (H : OmegaStandard E nums omega)
    (ext : ∀ a b,(∀ i,rawMem E i a ↔ rawMem E i b)→a=b)
    (memWF : WellFounded (rawMem E)) (wf : WellFounded B.Depends)
    (parser : B.ValidDirectParser E nums (nums 0) (nums 1) (nums 2) (nums 3))
    (tags : DirectSyntaxTags (rawMem E) (nums 0) unary (nums 3))
    (hn : rawMem E (nums 1) unary) (hb : rawMem E (nums 2) unary) (hnb : nums 1≠nums 2)
    (pair : ∀ a b,∃ p,ModelsSetPair (rawMem E) p a b)
    (ins : HasInternalInsert (rawMem E))
    (coll : CollectsBoundedOverTuple (rawMem E)) (sep : SeparatesBoundedPredicates (rawMem E))
    (union : HasInternalUnion (rawMem E))
    (sat : ∀ n J (T : ActualOriginalIndexedTheory (E:=E) nums B (n+1) J),
      ∀ Q : RawBank.OriginalTaggedTestRead.{0} (E:=E) B wf nums
        (RawBank.originalMarkedSubformulaFragment wf parser H.nat_injective)
        n J T.typeRoots,Q.Q.holds big)
    {n J : ℕ} (T : ActualOriginalIndexedTheory (E:=E) nums B (n+1) J)
    (Q : RawBank.OriginalTaggedTestRead.{0} (E:=E) B wf nums
      (RawBank.originalMarkedSubformulaFragment wf parser H.nat_injective) n J T.typeRoots) :
    Q.Q.holds (finitePairBaseReduct D big) := by
  let small := finitePairBaseReduct D big
  let raw (U : RelationTape D) := addressEqualityTape nums U
  have rawEq (U : RelationTape D) (v : Fin 2→D) : raw U 2 (nums 0) v ↔ v 0=v 1 :=
    addressEqualityTape_at nums H.nat_injective U 0 v
  have unaddress (U : RelationTape D) : originalAddressTape nums (raw U)=U := by
    funext k l v
    apply propext
    exact addressEqualityTape_at nums H.nat_injective U (l+1) v
  have tapes : FixedLowerOriginalTapeAgreement nums (raw small) (raw big) := by
    exact fixedLower_address_tapes_agree nums H.nat_injective big
  let run := DeltaFormula.rawRunResultF DeltaFormula.fixedLowerRewriteInstructionF
  refine B.saturation_from_actual_bounded_witness_transport big small wf parser H tags hn hb hnb
    pair coll sep union sat T Q run omega ?_ ?_
  · intro i p v z hi hQ
    obtain ⟨typed,marked⟩ := T.typedMarked i hi p v z hQ
    exact actual_fixed_lower_transport_raw_run H ext pair coll sep union ins parser
      ⟨0,typed,marked⟩ (memWF.apply p)
  · intro i p v z out cert hi hQ hRun
    obtain ⟨typed,marked⟩ := T.typedMarked i hi p v z hQ
    obtain ⟨moved,movedMarked,read⟩ :=
      (FixedLowerTypedReadback.of_bounded_result H ext parser tags hn hb hnb tapes (memWF.apply p) hRun)
        0 typed marked
    refine ⟨moved,movedMarked,?_⟩
    intro assignment
    have old := B.originalMarkedParserRow_true_iff wf H parser tags hn hb hnb typed marked
      (raw small) (rawEq small) assignment
    have new := B.originalMarkedParserRow_true_iff wf H parser tags hn hb hnb moved movedMarked
      (raw big) (rawEq big) assignment
    rw [unaddress small] at old
    rw [unaddress big] at new
    exact new.symm.trans ((read assignment).trans old)

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.finite_pair_lower_preserves_native_actual_marked_saturation
