import IU4101LockParse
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

structure Frame (a b : N M) : Prop where
  scalar : integer a = integer b
  mainLen : lo (main a) = lo (main b)
  parent : lo (parentPart a) = 0 ↔ lo (parentPart b) = 0
  optional : lo (parentPart a) ≠ 0 → parentLabel a = parentLabel b ∧ lo (parentWord a) = lo (parentWord b)
  count : lo (triples a) = lo (triples b)
  lengths : ∀ i : N M, i < lo (triples a) →
    lo (hi (oldTriple a i)) = lo (hi (oldTriple b i)) ∧
    lo (hi (hi (oldTriple a i))) = lo (hi (hi (oldTriple b i)))

theorem frame (eq : physicalLabel a = physicalLabel b) : Frame a b := by
  obtain ⟨m,e⟩ := pair_split eq
  obtain ⟨opt,l⟩ := pair_split e
  obtain ⟨mainEq,tails⟩ := pair_split l
  have len := congrArg lo tails
  simp only [tripleTail,lo_tab] at len
  have prs : lo (parentPart a) = 0 ↔ lo (parentPart b) = 0 := by
    have g := congrArg lo opt
    by_cases x : lo (parentPart a) = 0 <;> by_cases y : lo (parentPart b) = 0
    · exact iff_of_true x y
    · simp only [optionalParentLabel,x,y,ite_true,ite_false,lo_cp] at g
      exact (IU823FO.nz g.symm).elim
    · simp only [optionalParentLabel,x,y,ite_true,ite_false,lo_cp] at g
      exact (IU823FO.nz g).elim
    · exact iff_of_false x y
  refine ⟨m,mainEq,prs,?_,len,?_⟩
  · intro g
    rw [optionalParentLabel,optionalParentLabel,ite_eq_right g,ite_eq_right (mt prs.mpr g)] at opt
    exact pair_split (pair_split opt).2
  · intro j jh
    have f := (label_fields a).2.2.2.2 j jh
    rw [eq,(label_fields b).2.2.2.2 j (len ▸ jh)] at f
    exact pair_split f.symm

theorem initial_len (P : RawPlan M) (g : Frame a b) :
    lo (initialWord P a) = lo (initialWord P b) := by
  by_cases z : lo (parentPart a) = 0
  · rw [initialWord,initialWord,ite_eq_left z,ite_eq_left (g.parent.mp z),g.mainLen]
  rw [initialWord,initialWord,ite_eq_right z,ite_eq_right (mt g.parent.mpr z),
    IU4101OrderedNumericWords.append_length,IU4101OrderedNumericWords.append_length,g.mainLen,
    liftedParent,liftedParent,lo_tab,lo_tab,(g.optional z).2]

theorem frame_len (P : RawPlan M) (g : Frame a b) (h : i ≤ lo (triples a)) :
    lo (wordPrefix P a i) = lo (wordPrefix P b i) := by
  let Q := fun j : N M => j ≤ lo (triples a) → lo (wordPrefix P a j) = lo (wordPrefix P b j)
  have d : D (base M) (fun t => Q (asN M t)) := by
    let k := Num.norm (V.root M)
    exact (k.le (Num.const _)).imp ((word_prefix_code P (Num.const a) k).lo.eq
      (word_prefix_code P (Num.const b) k).lo)
  apply D.ind (r:=Q) d _ _ i h
  · intro _
    rw [word_prefix_zero,word_prefix_zero,initial_len P g]
  · intro j ih high
    have jh := Sle.mp high
    rw [word_prefix_succ,word_prefix_succ,IU4101OrderedNumericWords.append_length,
      IU4101OrderedNumericWords.append_length,snoc_len,snoc_len,ih (.inr jh),(g.lengths j jh).2]

theorem physical_length (P : RawPlan M) (eq : physicalLabel a = physicalLabel b) :
    lo (physicalWord P a) = lo (physicalWord P b) := by
  rw [physicalWord,physicalWord,← (frame eq).count]
  exact frame_len P (frame eq) (.inl rfl)

theorem front (g : Frame a b) (all : SemanticWord P B C E d r (physicalWord P a) (physicalWord P b))
    (h : i ≤ lo (triples a)) :
    SemanticWord P B C E d r (wordPrefix P a i) (wordPrefix P b i) := by
  let F := fun i => SemanticWord P B C E d r (wordPrefix P a i) (wordPrefix P b i)
  have code : TestCode F := fun j => semantic_word_code P B C E (V.const d) (Num.const r)
    (word_prefix_code P (Num.const a) j) (word_prefix_code P (Num.const b) j)
  refine descend code ?_ ?_ h
  · intro j jh hj
    unfold F at hj
    rw [word_prefix_succ,word_prefix_succ] at hj
    have len := frame_len P g (.inr jh)
    have a' := unpack (by rw [snoc_len,snoc_len,len]) (g.lengths j jh).2 hj
    exact (unsnoc len a'.1).1
  · unfold F
    rwa [show wordPrefix P b (lo (triples a)) = physicalWord P b by rw [g.count]; rfl]

end IU4101Lock
