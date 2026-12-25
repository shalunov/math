import IUGregoryActualUpperWholeBoundedWitness
import IUGregoryActualTypedOriginalReadback
import IUGregoryFiniteVocabularyFormulaReader

open Set Function
open scoped Classical
universe u

namespace InvariantsUniversality.GregoryFragment

/-- Native transport to the actual four-symbol interpreted tape.
The bounded program uses only standard omega and the true free
width as parameters. The arbitrary-countable roster is handled at
the same literal original indexed test by actual collection. -/
theorem finite_pair_upper_preserves_native_actual_marked_saturation
    {D : Type} (codec : FiniteTapeCodec D) (background : RelationTape D)
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega unary : ℕ} {B : RawBank}
    (H : OmegaStandard E nums omega)
    (ext : ∀ a b,(∀ i,rawMem E i a ↔ rawMem E i b)→a=b)
    (wf : WellFounded B.Depends)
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
        n J T.typeRoots,Q.Q.holds (codec.expand background))
    {n J : ℕ} (T : ActualOriginalIndexedTheory (E:=E) nums B (n+1) J)
    (Q : RawBank.OriginalTaggedTestRead.{0} (E:=E) B wf nums
      (RawBank.originalMarkedSubformulaFragment wf parser H.nat_injective) n J T.typeRoots) :
    Q.Q.holds codec.interpret := by
  let R := rawMem E
  let A := addressEqualityTape nums (codec.expand background)
  let C := addressEqualityTape nums codec.interpret
  have idA : ∀ s : Fin 2→D,A 2 (nums 0) s ↔ s 0=s 1 :=
    fun s=>addressEqualityTape_at nums H.nat_injective (codec.expand background) 0 s
  have idC : ∀ s : Fin 2→D,C 2 (nums 0) s ↔ s 0=s 1 :=
    fun s=>addressEqualityTape_at nums H.nat_injective codec.interpret 0 s
  have origA : originalAddressTape nums A = codec.expand background := by
    funext k l t
    exact propext (addressEqualityTape_at nums H.nat_injective (codec.expand background) (l+1) t)
  have origC : originalAddressTape nums C = codec.interpret := by
    funext k l t
    exact propext (addressEqualityTape_at nums H.nat_injective codec.interpret (l+1) t)
  have atoms : ActualUpperAtomAgreement nums C A := by
    intro w k l args t
    rw [origA]
    exact (Formula.realize_codeRelationAt codec background k l args t).trans
      (addressEqualityTape_at nums H.nat_injective codec.interpret (l+1) (t ∘ args)).symm
  obtain ⟨packet,hPacket⟩ := pair omega (nums (n+1))
  refine B.saturation_from_actual_bounded_witness_transport (codec.expand background) codec.interpret
    wf parser H tags hn hb hnb pair coll sep union sat T Q DeltaFormula.upperFormulaWitnessF packet ?_ ?_
  · intro i p y z hi source
    obtain ⟨typed,mark⟩ := T.typedMarked i hi p y z source
    exact H.actual_upper_bounded_witness_exists ext parser wf pair ins coll sep union hPacket typed mark
  · intro i p y z out cert hi source run
    obtain ⟨typed,mark⟩ := T.typedMarked i hi p y z source
    obtain ⟨outTyped,outMarked,read⟩ :=
      H.actual_upper_bounded_witness_sound ext parser wf tags hn hb hnb idC idA atoms hPacket typed mark run
    refine ⟨outTyped,outMarked,fun t=>?_⟩
    have readOld := B.originalMarkedParserRow_true_iff wf H parser tags hn hb hnb typed mark C idC t
    have readNew := B.originalMarkedParserRow_true_iff wf H parser tags hn hb hnb outTyped outMarked A idA t
    rw [origC] at readOld
    rw [origA] at readNew
    exact readNew.symm.trans ((read t).trans readOld)

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.finite_pair_upper_preserves_native_actual_marked_saturation
