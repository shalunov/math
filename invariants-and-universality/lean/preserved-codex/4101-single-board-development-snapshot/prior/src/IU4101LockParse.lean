import IU4101LockLimit
open IU4101LookupBank IU4101UniformRawLeaf IU4101RenderedObservation IU4101MovedCoordinate
open IU4101SafeRungCutoff IU4101WholeRosterCutoff IU4101ExtractOldPaths IU4101LimitMarkerDigits
open IU4101BottomBoard
open IU4101DistinctRows IU4101ProjectedRoster IU4101ContinuationRoster IU4101LateSlotsFresh
open IU4101RungSpacing IU4101DistinctOldMatches IU4101CanonicalRawPoint IU4101LookupPoolAlignment
open IU4101RawCoordinates IU4101SelectedTail IU4101FreeSlotAction IU4101PhysicalChildFiber
open IU4101FreeFreshMatch IU4101PhysicalConeAction
open IU4101LimitFreshSlot IU4101CanonicalLimitPacket IU4101PathPrefixTransport IU4101CanonicalPaths
open IU4101CanonicalLimitRoster
open IU4101AlignedBottomFresh IU4101BottomWords IU4101CanonicalBottomBank IU4101CanonicalBottomMatches
open IU4101RecordKeyFilter IU4101ActualMixedChild IU4101MixedWarmChild IU4101FreshScalar
open IU4101ActualSuccessorNOR IU4101PhysicalPacketRoster IU4101UpperSemanticPlacement
open IU4101PhysicalRecordRestriction IU4101RenderedRestrictionWords IU4101PhysicalCandidate
open IU4101PhysicalLabelWord IU4101PhysicalInteger IU4101MixedPhysicalPlacement IU4101MixedTemplate
open IU4101FreshCanonicalChild IU4101RankLabelledDemands IU4101PhysicalLookupJoin
open IU4101CanonicalObservations IU4101CanonicalDemandTransfer IU4101FirstSuccessorRestriction
open IU4101LowerFamilyPlacement IU4101OrdinalRecordRoster
open IU4101MarkerSpine IU4101BottomOrdinalWire IU4101RawNameCircuit IU4101ZeroPrefix
open IU4101BottomPhysicalPlacement IU4101RestrictionSemanticCongruence IU4101UpperFieldRoster
open IU4101UpperOnlyPlacement IU4101LimitRungClasses
open IU4101LimitBranchInjective IU4101LimitFreeBranch IU4101OrdinalWords IU4101LimitEndpointPlacement
open IU4101PhysicalWordSemantics
open IU4101MarkerOwnership IU4101ParentWordLift IU4101SuccessorRecords
open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101OrdinalAlphabet IU4101PhysicalEdgeRows IU4101LimitActualPath
open IU4101ConeSupport IU4101LimitLocation IU4101FrozenAncestors IU4101PhysicalFreeze IU4101TypedGuardTests
open IU4101TwoSortStage IU4101NumericBorel IU4101OrderedNumericWords IU4101DepthSort
open IU4101DemandCoordinates IU4101SortedDemandClosure IU4101ContinuationDenseLean
open IU4101SignedDemandRoster IU4101CoreRequestSequence IU4101SingleMatching
open IU4101SingleTreeDock IU4101TemporaryTreeCompletion IU4101MatchingCertificate
open IU4101FreezeRoster IU4101ClosedPathFreeze IU4101FiniteTreeExtension IU4101FiniteBasis
open IU4101ClosedShapeCode IU4101SignedBasis IU4101Fusion IU4102.Native Classical
noncomputable section
namespace IU4101Lock
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 50000000
set_option maxRecDepth 17500

variable {P : RawPlan M} {L W U x y : M.obj} {w p q : N M}

variable {B C E d : M.obj} {r t a b c e i j n : N M}

theorem unpack (left : lo a = lo b) (right : lo c = lo e)
    (h : SemanticWord P B C E d r (append a c) (append b e)) :
    SemanticWord P B C E d r a b ∧ SemanticWord P B C E d r c e := by
  obtain ⟨u,v⟩ := append_semantic_injective (symbolAt P B C E d r) a c b e left right h.2
  exact ⟨⟨left,u⟩,right,v⟩

theorem unsnoc (len : lo a = lo b) (h : SemanticWord P B C E d r (snoc a c) (snoc b e)) :
    SemanticWord P B C E d r a b ∧ symbolAt P B C E d r c = symbolAt P B C E d r e := by
  refine ⟨⟨len,?_⟩,?_⟩
  · intro j jh
    have z := h.2 j (by rw [snoc_len]; exact ltS.mpr (.inr jh))
    rw [snoc_read_old _ _ jh,snoc_read_old _ _ (len ▸ jh)] at z
    exact z
  · have z := h.2 (lo a) (by rw [snoc_len]; exact next _)
    rw [snoc_read_last,len,snoc_read_last] at z
    exact z

/-- Internal backward propagation, implemented by ordinary coded
forward induction. Only the length up to the actual cap is used. -/
theorem descend {F : N M → Prop} (df : TestCode F)
    (back : ∀ k : N M, k < n → F (S k) → F k) (fin : F n) {j : N M} (jh : j ≤ n) : F j := by
  let Q := fun i : N M => j ≤ i → i ≤ n → F i → F j
  have code : D (base M) (fun t => Q (asN M t)) := by
    let i := Num.norm (V.root M)
    exact ((Num.const j).le i).imp ((i.le (Num.const n)).imp ((df i).imp (df (Num.const j))))
  have all (i : N M) : Q i := by
    apply D.ind (r:=Q) code _ _ i
    · rintro (eq|z) _ f
      · exact eq.symm ▸ f
      · exact (lt0 _ z).elim
    · intro k ih low high h
      rcases low with eq|lt
      · exact eq.symm ▸ h
      · have kn := Sle.mp high
        exact ih (ltS.mp lt) (.inr kn) (back k kn h)
  exact all n jh (.inl rfl) fin

theorem word_object (h : SemanticWord P B C E d r a b) :
    IU4101OrdinalWords.wordAt P B C E d r a = IU4101OrdinalWords.wordAt P B C E d r b := by
  have spec := word_at_spec P B C E d r
  apply IU311Internal.On.ext (h.1 ▸ (spec a).1.1) (spec b).1.1
  intro z zh
  let k := (⟨z,IU311Internal.bounded_nat (lo b) z zh⟩ : N M)
  have ka : k < lo a := h.1.symm ▸ (show k < lo b from zh)
  rw [(spec a).2 _ ka,(spec b).2 _ zh,show asN M z = k from asN_v k]
  exact h.2 _ ka

theorem same_entry (h : SemanticWord P B C E d r a b) :
    IU4101OrdinalWords.entry P B C E d r a = IU4101OrdinalWords.entry P B C E d r b := by
  rw [IU4101OrdinalWords.entry,IU4101OrdinalWords.entry,h.1,word_object h]

theorem same_record (rr : rRank a = rRank b)
    (h : SemanticRecord P B C E d a b) : realize P B C E d a = realize P B C E d b := by
  have eq : triplesAt P B C E d (sRank a) (rRank a) (triples a) =
      triplesAt P B C E d (sRank b) (rRank b) (triples b) := by
    have t := triples_read P B C E d
    apply IU311Internal.On.ext (h.tripleLength ▸ (t (sRank a) (rRank a) (triples a)).1)
      (t (sRank b) (rRank b) (triples b)).1
    intro z zh
    let k := (⟨z,IU311Internal.bounded_nat (lo (triples b)) z zh⟩ : N M)
    have ka : k < lo (triples a) := h.tripleLength.symm ▸ (show k < lo (triples b) from zh)
    obtain ⟨key,num,v⟩ := h.tripleFields k ka
    rw [(t _ _ _).2 _ ka,(t _ _ _).2 _ zh,show asN M z = k from asN_v k,
      tripleAt,tripleAt,key,num,same_entry v,rr]
  change M.ordered (integer a).v (M.ordered (IU4101OrdinalWords.entry P B C E d (rRank a) (main a))
    (M.ordered (lo (triples a)).v (triplesAt P B C E d (sRank a) (rRank a) (triples a)))) =
    M.ordered (integer b).v (M.ordered (IU4101OrdinalWords.entry P B C E d (rRank b) (main b))
    (M.ordered (lo (triples b)).v (triplesAt P B C E d (sRank b) (rRank b) (triples b))))
  rw [h.scalar,same_entry h.mainWord,h.tripleLength,eq,rr]

end IU4101Lock
