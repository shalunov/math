import IUPrintedLimitTransferRosterSeamsStock
import IUPrintedLimitTransferMeasurableStock
import IUPrintedLimitTransferSaturationStock

universe u
namespace InvariantsUniversality.Chapter4.Interval.ErasureNames
open Set Function Ordinal MeasureTheory Order
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
variable {b : Ordinal.{u}} [Countable (Rank b)]

abbrev RetainedBefore (S : Set (Rank b)) (lam : Rank b) :=
  {q : Rank b // q∈S ∧ q<lam}

def retainedBeforeIso (S : Set (Rank b)) (lam : Rank b) (hLam : lam∈S) :
    RetainedBefore S lam ≃o Iio (⟨lam,hLam⟩ : S) where
  toFun q := ⟨⟨q.1,q.2.1⟩,q.2.2⟩
  invFun q := ⟨q.1.1,q.1.2,q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

omit [Countable (Rank b)] in
theorem transferRank_exact (S : Set (Rank b)) (lam : Rank b) (hLam : lam∈S) :
    (retainedRankIso S ⟨lam,hLam⟩).1=
      Ordinal.type ((· < ·) : RetainedBefore S lam→RetainedBefore S lam→Prop) :=
  (retainedRankIso_cut ⟨lam,hLam⟩).trans
    ((retainedBeforeIso S lam hLam).toRelIsoLT.ordinalType_congr).symm

structure PrintedLimitTransferCompressionConclusion
    (H : Set (RawPlacementPresentation b)) (S : Set (Rank b)) (lam : Rank b) : Prop where
  realization :
    ∃ (F : RawPlacementPresentation b→RawPlacementPresentation (retainedOrderType S))
      (beta : Rank (retainedOrderType S)) (schema : ℕ→ℕ→Option (Before beta)),
      beta.1=Ordinal.type ((· < ·) : RetainedBefore S lam→RetainedBefore S lam→Prop) ∧
      IsSuccLimit beta.1 ∧
      Measurable F ∧
      SourceUsesTypedPaths schema (Set.range F) ∧
      (∀ x q,q≠beta→ExtensionalAt (F x) q) ∧
      (∀ x∈H,∀ y∈H,PlacementEq x y ↔ PlacementEq (F x) (F y)) ∧
      (∀ x∈H,∀ y∈H,∀ t : Rank (retainedOrderType S),PlacementFirstDifference (F x) (F y) t →
        ¬PlacementRosterLe (F x) (F y) t ∧ ¬PlacementRosterLe (F y) (F x) t)

/-- The compression arm of Transfer of a limit level (tf:pathtransfer).
Both preservation and reflection of the original equivalence and the
incomparable-first-difference conclusion still hold, with genuinely typed
paths at the retained limit rank. -/
theorem printed_limit_transfer_compression_4_5_9
    (H : Set (RawPlacementPresentation b)) (S : Set (Rank b)) (hH : AnalyticSet H)
    (hPattern : ComparableDifferencePattern H S) (lam : Rank b)
    (hLam : lam∈S) (hLimit : IsSuccLimit lam.1) (hCof : TransferCofinal S lam)
    (schema : ℕ→ℕ→Option (Before lam)) (hMode : SourceUsesTypedPaths schema H) :
    PrintedLimitTransferCompressionConclusion H S lam := by
  constructor
  let : Nonempty (NameFlagDescription b) := ⟨⟨lam,0,[],.nil⟩⟩
  let e := retainedRankIso S
  let : Countable (Rank (retainedOrderType S)) := e.symm.injective.countable
  let D : ErasureReaders H S := fun r hr=>(omittedReader_of_chain hH
    (fixedPrefixChain_of_comparable H r (fun x hx y hy hD=>(hPattern x hx y hy r hD).2 hr))).some
  let beta := e ⟨lam,hLam⟩
  let R := transferRaw hCof e hLam schema D
  let F := transferSaturation beta ∘ R
  let targetSchema := transferEncodedSchema (transferLimitSchema hCof e hLam schema)
  have hb : beta.1<retainedOrderType S := beta.2
  have hc : 0<retainedOrderType S := zero_le.trans_lt hb
  have hSeam := transferRaw_rosterSeams hCof e hLam schema D hLimit hMode
  have hh := transferRosterSeams_reduces e D hc hPattern hSeam
  have hf := (transferSaturation_measurable beta).comp (transferRaw_measurable hCof e hLam schema D)
  have hr (x y : RawPlacementPresentation b) (q : Rank (retainedOrderType S)) :
      PlacementRosterLe (F x) (F y) q ↔ PlacementRosterLe (R x) (R y) q := transferSaturation_roster beta _ _ q
  refine ⟨F,beta,targetSchema,transferRank_exact S lam hLam,
    transferTarget_isSuccLimit hCof e hLam hLimit,hf,?_,
    fun x q h=>transferSaturation_extensional beta (R x) q h,?_,?_⟩
  · rintro _ ⟨x,rfl⟩ i
    simpa only [F,Function.comp_apply,transferSaturation,ite_true] using
      transferRaw_typed hCof e hLam schema D x i
  · intro x hx y hy
    simpa only [PlacementEq,hr] using hh.1 x hx y hy
  · intro x hx y hy t
    simpa only [PlacementFirstDifference,hr] using hh.2 x hx y hy t

end
end InvariantsUniversality.Chapter4.Interval.ErasureNames
#print axioms InvariantsUniversality.Chapter4.Interval.ErasureNames.printed_limit_transfer_compression_4_5_9
