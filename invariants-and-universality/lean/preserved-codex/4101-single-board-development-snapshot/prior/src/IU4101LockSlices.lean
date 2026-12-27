import IU4101LockLower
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

def blocks (P : RawPlan M) (L : M.obj) (r a : N M) :=
  iter (emptyNum M) (fun i z => append z (liftedOldWord P L r a i))

theorem blocks_code (P : RawPlan M) (L : M.obj) (r a : N M) : MapCode (blocks P L r a) := by
  intro Γ A n dn
  exact Num.iter (s:=fun _ i z => append z (liftedOldWord P L r a i))
    (Num.const (emptyNum M)) dn (append_code (Num.norm (V.last A.up))
      (lifted_old_word_code P L (Num.const r) (Num.const a) (Num.norm (V.last A)).up))

theorem blocks_succ (P : RawPlan M) (L : M.obj) (r a i : N M) :
    blocks P L r a (S i) = append (blocks P L r a i) (liftedOldWord P L r a i) :=
  iter_succ (s:=fun i z => append z (liftedOldWord P L r a i)) (emptyNum M) (fun di dz => append_code dz (lifted_old_word_code P L (Num.const r) (Num.const a) di)) i

theorem labels_read (len : lo a = lo b) (e : oldLabels a = oldLabels b) (hi' : i < lo a) :
    physicalLabel (look a i) = physicalLabel (look b i) := by
  have code (x : N M) : Inside (fun j => physicalLabel (look x j)) :=
    graph_exists (IU4101PhysicalLabelWord.label_code ((Num.const x).look (Num.norm (V.root M))))
  have eq := congrArg (fun z => look z i) e
  rw [oldLabels,oldLabels,look_tab (code a) hi',look_tab (code b) (len ▸ hi')] at eq
  exact eq

theorem one_length (P : RawPlan M) (L : M.obj) (r : N M) (len : lo a = lo b)
    (e : oldLabels a = oldLabels b) (hi' : i < lo a) :
    lo (liftedOldWord P L r a i) = lo (liftedOldWord P L r b i) := by
  simp only [liftedOldWord,lo_tab,physical_length P (labels_read len e hi')]

theorem blocks_length (P : RawPlan M) (L : M.obj) (r : N M) (len : lo a = lo b)
    (e : oldLabels a = oldLabels b) (ih : i ≤ lo a) :
    lo (blocks P L r a i) = lo (blocks P L r b i) := by
  let Q := fun j : N M => j ≤ lo a → lo (blocks P L r a j) = lo (blocks P L r b j)
  have dc : D (base M) (fun t => Q (asN M t)) := by
    let z := Num.norm (V.root M)
    exact (z.le (Num.const (lo a))).imp ((blocks_code P L r a z).lo.eq (blocks_code P L r b z).lo)
  apply D.ind (r:=Q) dc _ _ i ih
  · intro _
    have first (x : N M) : blocks P L r x 0 = emptyNum M :=
      iter_zero _ (fun di dz => append_code dz (lifted_old_word_code P L (Num.const r) (Num.const x) di))
    rw [first,first]
  · intro j h jh
    have l := Sle.mp jh
    rw [blocks_succ,blocks_succ,IU4101OrderedNumericWords.append_length,
        IU4101OrderedNumericWords.append_length,h (.inr l),one_length P L r len e l]

theorem split_blocks (len : lo a = lo b) (e : oldLabels a = oldLabels b)
    (eq : SemanticWord P B C E d r (liftedPathWords P L r a) (liftedPathWords P L r b))
    (ih : i < lo a) :
    SemanticWord P B C E d r (liftedOldWord P L r a i) (liftedOldWord P L r b i) := by
  let F := fun z => SemanticWord P B C E d r (blocks P L r a z) (blocks P L r b z)
  have dc : TestCode F := fun z => semantic_word_code P B C E (V.const d) (Num.const r)
    (blocks_code P L r a z) (blocks_code P L r b z)
  have parts (j : N M) (jh : j < lo a) (g : F (S j)) : F j ∧
      SemanticWord P B C E d r (liftedOldWord P L r a j) (liftedOldWord P L r b j) := by
    unfold F at g
    rw [blocks_succ,blocks_succ] at g
    exact unpack (blocks_length P L r len e (.inr jh)) (one_length P L r len e jh) g
  have end' : F (lo a) := by
    unfold F
    rw [show blocks P L r b (lo a) = liftedPathWords P L r b by rw [len]; rfl]
    exact eq
  exact (parts i ih (descend dc (fun _ jh g => (parts _ jh g).1) end' (Sle.mpr ih))).2

theorem endpoint_split {m m' : N M}
    (eq : Common P B C E d r (cp (cp m (endpointLabelBody a c)) (endpointWord P L r a c))
      (cp (cp m' (endpointLabelBody b e)) (endpointWord P L r b e))) :
    m = m' ∧ lo a = lo b ∧ oldLabels a = oldLabels b ∧
    SemanticWord P B C E d r (liftedPathWords P L r a) (liftedPathWords P L r b) ∧
    SemanticWord P B C E d r c e := by
  simp only [Common,lo_cp,hi_cp] at eq
  obtain ⟨mm,lab⟩ := pair_split eq.1
  obtain ⟨free,t⟩ := pair_split lab
  obtain ⟨count,old⟩ := pair_split t
  have len : lo (liftedPathWords P L r a) = lo (liftedPathWords P L r b) := by
    change lo (blocks P L r a (lo a)) = lo (blocks P L r b (lo b))
    rw [← count]
    exact blocks_length P L r count old (.inl rfl)
  have total : lo (endpointWord P L r a c) = lo (endpointWord P L r b e) := by
    rw [endpointWord,endpointWord,IU4101OrderedNumericWords.append_length,
      IU4101OrderedNumericWords.append_length,free,len]
  exact ⟨mm,count,old,unpack len free ⟨total,fun j h => eq.2 j h (total ▸ h)⟩⟩

end IU4101Lock
