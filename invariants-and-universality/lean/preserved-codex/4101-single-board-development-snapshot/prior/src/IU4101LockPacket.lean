import IU4101LockCross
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

variable {B C E d t g : M.obj} {r u a b c e i j n : N M}

def Display (P : RawPlan M) (B C E d t : M.obj) (r a b : N M) :=
  physicalLabel a = physicalLabel b ∧
    Cross P B C E d t r (physicalWord P a) (physicalWord P b)

theorem display_code (P : RawPlan M) (B C E d t : M.obj) {r a b : Γ → N M}
    (dr : Num A r) (da : Num A a) (db : Num A b) :
    D A (fun x => Display P B C E d t (r x) (a x) (b x)) :=
  ((IU4101PhysicalLabelWord.label_code da).eq (IU4101PhysicalLabelWord.label_code db)).and
    (cross_code P B C E d t dr (word_code P da) (word_code P db))

structure ParentDisplay (P : RawPlan M) (B C E d t : M.obj) (a b : N M) : Prop where
  label : optionalParentLabel a = optionalParentLabel b
  empty : lo (parentPart a) = 0 ↔ lo (parentPart b) = 0
  old : lo (parentPart a) ≠ 0 → Cross P B C E d t (rRank a) (liftedParent P a) (liftedParent P b)

theorem no_parent {M : Model.{u}} {P : RawPlan M} {B C E d t : M.obj} {a b : N M}
    (p₁ : parentPart a = noParent M) (p₂ : parentPart b = noParent M) :
    ParentDisplay P B C E d t a b := by
  simp only [noParent] at p₁ p₂
  constructor
  · rw [optionalParentLabel,optionalParentLabel,p₁,p₂,lo_cp,ite_eq_left rfl,ite_eq_left rfl]
  · rw [p₁,p₂]
  · exact fun z => (z (by rw [p₁,lo_cp])).elim

theorem inherited (ha : IU4102.ord P.a) (au : active P u) (ar : active P r)
    (le : IU4102.le (rank P.I u) (rank P.I r)) (ra : rRank a = r) (rb : rRank b = r)
    (aa : lo (parentPart a) ≠ 0) (bb : lo (parentPart b) ≠ 0)
    (ea : parentRank a = u) (eb : parentRank b = u)
    (label : parentLabel a = parentLabel b)
    (word : Cross P B C E d t u (parentWord a) (parentWord b)) :
    ParentDisplay P B C E d t a b := by
  refine ⟨?_,iff_of_false aa bb,fun _ => ?_⟩
  · rw [optionalParentLabel,optionalParentLabel,ite_eq_right aa,ite_eq_right bb,label,word.1]
  · refine ⟨by rw [liftedParent,liftedParent,lo_tab,lo_tab,word.1],?_⟩
    intro j jh
    rw [liftedParent,lo_tab] at jh
    rw [lifted_parent_read P a jh,lifted_parent_read P b (word.1 ▸ jh),ra,rb,ea,eb]
    exact (cross_lift ha au ar le).mpr (word.2 j jh)

theorem display (sr : sRank a = sRank b) (rr : rRank a = rRank b)
    (sa : active P (sRank a)) (ra : active P (rRank a))
    (mk : MarkStep P (sRank a) (rRank a))
    (pa : ParentDisplay P B C E d t a b)
    (same : IU4101PhysicalCandidate.realize P B C E d a = IU4101PhysicalCandidate.realize P B C E t b) :
    Display P B C E d t (rRank a) a b := by
  unfold IU4101PhysicalCandidate.realize at same
  rw [← sr,← rr] at same
  obtain ⟨scalar,parts⟩ := op_inj same
  obtain ⟨mainE,trip⟩ := op_inj parts
  obtain ⟨count,graph⟩ := op_inj trip
  have len : lo (triples a) = lo (triples b) := N.ext count
  have word : Cross P B C E d t (rRank a) (main a) (main b) := cross_entry mainE
  have tri (j : N M) (h : j < lo (triples a)) :
      symbolAt P B C E d (sRank a) (lo (oldTriple a j)) =
        symbolAt P B C E t (sRank a) (lo (oldTriple b j)) ∧
      lo (hi (oldTriple a j)) = lo (hi (oldTriple b j)) ∧
      Cross P B C E d t (rRank a) (hi (hi (oldTriple a j))) (hi (hi (oldTriple b j))) := by
    have e := congrArg (fun f => read M f j.v) graph
    change read M (triplesAt P B C E d (sRank a) (rRank a) (triples a)) j.v =
      read M (triplesAt P B C E t (sRank a) (rRank a) (triples b)) j.v at e
    rw [(triples_read _ _ _ _ _ _ _ _).2 j.v h,(triples_read _ _ _ _ _ _ _ _).2 j.v (len ▸ h),asN_v] at e
    obtain ⟨l,m⟩ := op_inj e
    exact ⟨l,N.ext (op_inj m).1,cross_entry (op_inj m).2⟩
  constructor
  · have tail : tripleTail a = tripleTail b := by
      unfold tripleTail
      rw [← len]
      apply tab_congr_inside
      · exact fun dz => triple_number_length_code (Num.const a) dz
      · exact fun dz => triple_number_length_code (Num.const b) dz
      intro j h
      unfold tripleNumberLength
      rw [(tri j h).2.1,(tri j h).2.2.1]
    have eq : integer a = integer b := N.ext scalar
    rw [physicalLabel,physicalLabel,eq,pa.label,tail,word.1]
  let F (j : N M) := j ≤ lo (triples a) →
    Cross P B C E d t (rRank a) (wordPrefix P a j) (wordPrefix P b j)
  have dc : D (base M) (fun y => F (asN M y)) := by
    let k := Num.norm (V.root M)
    exact (k.le (Num.const _)).imp (cross_code P B C E d t (Num.const _)
      (word_prefix_code P (Num.const a) k) (word_prefix_code P (Num.const b) k))
  unfold physicalWord
  rw [← len]
  apply D.ind (r:=F) dc _ _ _ (.inl rfl)
  · intro _
    rw [word_prefix_zero,word_prefix_zero,initialWord,initialWord]
    by_cases z : lo (parentPart a) = 0
    · rw [ite_eq_left z,ite_eq_left (pa.empty.mp z)]
      exact word
    rw [ite_eq_right z,ite_eq_right (mt pa.empty.mpr z)]
    exact cross_append (pa.old z) word
  intro j ih h
  have less := Sle.mp h
  rw [word_prefix_succ,word_prefix_succ]
  refine cross_append (cross_snoc (ih (.inr less)) ?_) (tri j less).2.2
  rw [entryMarker,entryMarker,← sr,← rr]
  exact cross_mark sa ra mk (tri j less).1

end IU4101Lock
