import IU4101ChartLimitLetters
open IU4101LimitMarkerDigits IU4101LimitActualDigits IU4101LimitAlphabet IU4101LimitFreeBranch
open IU4101LimitBranchInjective IU4101LimitMessages IU4101CanonicalPaths IU4101LimitActualPath

open IU4101DepthSort
open IU4101EarlySemanticChain IU4101SemanticSuccessor IU4101ParentedSuccessorReadout
open IU4101LimitLocation IU4101LimitSemanticSplice IU4101BottomOrdinalWire IU4101ZeroPrefix
open IU4101MarkerOwnership IU4101SuccessorDigits IU4101CanonicalObservations IU4101CanonicalRawPoint
open IU4101ParentedValueBank IU4101ActualSuccessorNOR IU4101CanonicalPaths IU4101CanonicalLimitRoster
open IU4101ParentWordLift
open IU4101SuccessorAlphabet IU4101RenderedRestrictionWords IU4101PhysicalRecordRestriction IU4101PhysicalLookupJoin IU4101UpperRenderedWord IU4101Lock
open IU4101RenderVectors IU4101PhysicalLabelWord IU4101RecordKeyFilter IU4101RestrictionSemanticCongruence
open IU4101PhysicalKeyBorel IU4101SuccessorRecords IU4101PhysicalPacketRoster IU4101RankLabelledDemands
open IU4101UpperSemanticPlacement IU4101LookupBank IU4101TwoSortSeparation IU4101PhysicalInteger IU4101OrdinalWords
open IU4101FreshCanonicalChild IU4101PhysicalCandidate IU4101OrdinalRecordRoster IU4101PhysicalWordSemantics
open IU4101LimitEndpointPlacement IU4101CanonicalLimitPacket IU4101BottomPhysicalPlacement
open IU4101LimitFreshSlot IU4101CanonicalBottomBank IU4101BottomBoard IU4101PhysicalRecordRestriction IU4101UpperFieldRoster

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101OrdinalAlphabet IU4101PhysicalEdgeRows IU4101LimitActualPath
open IU4101TypedGuardTests IU4101TwoSortStage IU4101NumericBorel IU4101OrderedNumericWords
open IU4101PhysicalFreeze IU4101CoreRequestSequence IU4101SingleMatching IU4101SingleTreeDock
open IU4101TemporaryTreeCompletion IU4101MatchingCertificate IU4101FiniteBasis
open IU4101ClosedShapeCode IU4101SignedBasis IU4101Fusion IU4102.Native Classical
open IU4101FiniteRenderBorel IU4101CircuitExtension IU4101UniformRawLeaf
open IU4101LimitRungClasses IU4101UniformRankEquations IU4101MarkerSpine IU4101LookupPoolAlignment
noncomputable section
namespace IU4101Chart
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 65000000
set_option maxRecDepth 18000

variable (s : Setting M) (h : Batch M) {D₀ d t x y : M.obj} {a b r k l n m j : N M}



variable {i : N M} {w y' : M.obj}

abbrev msg (s : Setting M) (d : M.obj) (r i n : N M) (w : M.obj) :=
  messageNum s.P s.L s.W s.B s.C s.E d r i i n w

abbrev stripe (s : Setting M) (d : M.obj) (r i : N M) (w : M.obj) (k : N M) :=
  letterBlock s.P s.L s.W s.B s.C s.E d r i i w k

theorem msg_len (d t : M.obj) (r i n : N M) (w y' : M.obj) :
    lo (msg s d r i n w) = lo (msg s t r i n y') := by
  let F (k : N M) := lo (msg s d r i k w) = lo (msg s t r i k y')
  have code : D (base M) (fun x => F (asN M x)) := by
    let k := Num.norm (V.root M)
    exact (message_num_code s.P s.L s.W s.B s.C s.E (V.const d) (V.const w)
      (Num.const r) (Num.const i) (Num.const i) k).lo.eq
        (message_num_code s.P s.L s.W s.B s.C s.E (V.const t) (V.const y')
      (Num.const r) (Num.const i) (Num.const i) k).lo
  apply D.ind (r:=F) code _ _ n
  · unfold F msg
    rw [message_zero,message_zero]
  intro j eq
  unfold F msg
  rw [message_succ,message_succ,append_length,append_length,
    show lo (letterBlock s.P s.L s.W s.B s.C s.E d r i i w j) = i from lo_tab _ _,
    show lo (letterBlock s.P s.L s.W s.B s.C s.E t r i i y' j) = i from lo_tab _ _]
  exact congrArg (fun x => plus x i) eq

theorem message_iff (d t : M.obj) (r i n : N M) (w y' : M.obj) :
    Cross s.P s.B s.C s.E d t (rungIndex s.P s.L r i) (msg s d r i n w) (msg s t r i n y') ↔
      ∀ k : N M, k < n → Cross s.P s.B s.C s.E d t (rungIndex s.P s.L r i)
        (stripe s d r i w k) (stripe s t r i y' k) := by
  let F (k : N M) := Cross s.P s.B s.C s.E d t (rungIndex s.P s.L r i)
    (msg s d r i k w) (msg s t r i k y')
  have dc : TestCode F := fun k => cross_code s.P s.B s.C s.E d t (Num.const _)
    (message_num_code s.P s.L s.W s.B s.C s.E (V.const d) (V.const w)
      (Num.const r) (Num.const i) (Num.const i) k)
    (message_num_code s.P s.L s.W s.B s.C s.E (V.const t) (V.const y')
      (Num.const r) (Num.const i) (Num.const i) k)
  have split (k : N M) (g : F (S k)) : F k ∧ Cross s.P s.B s.C s.E d t (rungIndex s.P s.L r i)
        (stripe s d r i w k) (stripe s t r i y' k) := by
    unfold F msg at g
    rw [message_succ,message_succ] at g
    exact split_join (msg_len s d t r i k w y') ((lo_tab _ _).trans (lo_tab _ _).symm) g
  constructor
  · intro all k lt
    exact (split k (descend dc (fun j _ hj => (split j hj).1) all (Sle.mpr lt))).2
  intro all
  let Q (k : N M) := k ≤ n → F k
  have tc : D (base M) (fun x => Q (asN M x)) := by
    let k := Num.norm (V.root M)
    exact (k.le (Num.const _)).imp (dc k)
  apply D.ind (r:=Q) tc _ _ _ (.inl rfl)
  · intro _
    unfold F msg
    rw [message_zero,message_zero]
    exact ⟨rfl,fun j jh => (lt0 j (by simpa only [IU4101LimitMessages.emptyNum,lo_tab] using jh)).elim⟩
  intro k ih lt
  unfold F msg
  rw [message_succ,message_succ]
  exact cross_append (ih (.inr (Sle.mp lt))) (all _ (Sle.mp lt))

end IU4101Chart
