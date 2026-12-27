import IU4101ChartCodeLine
open IU4101LimitMarkerDigits IU4101LimitActualDigits IU4101LimitAlphabet IU4101LimitFreeBranch
open IU4101LimitBranchInjective IU4101LimitMessages IU4101CanonicalPaths IU4101LimitActualPath
open IU4101ClosedPathFreeze IU4101AddressedPacket IU4101SubtreeWordSwap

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



variable {f g : M.obj}
abbrev rise (s : Setting M) (r j : N M) := rungIndex s.P s.L r j

def atRung (s : Setting M) (d t f g : M.obj) (r j : N M) :=
  Display s.P s.B s.C s.E d t (rise s r j) (rowPkt s d f r j) (rowPkt s t g r j)

def recordEq (s : Setting M) (d t f g : M.obj) (r j : N M) :=
  IU4101PhysicalCandidate.realize s.P s.B s.C s.E d (rowPkt s d f r j) =
    IU4101PhysicalCandidate.realize s.P s.B s.C s.E t (rowPkt s t g r j)

theorem rung_adj (hr : Lim s r) (e : Earlier s h d t (rank s.P.I r)) (j : N M) :
    Adj s d t (beforeRank s.P (rise s r j)) (rise s r j) := by
  obtain ⟨au,su⟩ := rung_predecessor s.trees s.zero s.allocation hr.1 hr.2 j
  obtain ⟨av,rel⟩ := IU4101Lock.rung_info s hr.1 hr.2 j
  have lo := ladderRankBelow s.trees.ladders rel
  have u := (IU4101.leOrd s.trees.height (.inl e.here)).1 _ lo _ (IU4103.succMem su)
  have eq := e.below _ u
  change Alphabet s.P s.B s.C s.E d (rankIndex s.P _) = Alphabet s.P s.B s.C s.E t (rankIndex s.P _) at eq
  rw [rank_index_read au] at eq
  exact ⟨au,av,su,e.left,e.right,eq⟩

theorem rung_reads (hr : Lim s r) (e : Earlier s h d t (rank s.P.I r))
    (showing : atRung s d t f g r j) : recordEq s d t f g r j := by
  have a := along_exact s.P s.L s.B s.C s.E d f r j
  have b := along_exact s.P s.L s.B s.C s.E t g r j
  exact (parse (s:=s) (d:=d) (t:=t) (a.1.trans b.1.symm) (a.2.1.trans b.2.1.symm)
    (by rw [a.1,a.2.1]; exact rung_adj s h hr e j) (by rw [a.2.1]; exact showing)).realized

theorem from_rung (hr : Lim s r) (eq : recordEq s d t f g r j)
    (pa : ParentDisplay s.P s.B s.C s.E d t (rowPkt s d f r j) (rowPkt s t g r j)) :
    atRung s d t f g r j := by
  obtain ⟨pr,pre⟩ := rung_predecessor s.trees s.zero s.allocation hr.1 hr.2 j
  have a := along_exact s.P s.L s.B s.C s.E d f r j
  have b := along_exact s.P s.L s.B s.C s.E t g r j
  have v := (IU4101Lock.rung_info s hr.1 hr.2 j).1
  have out := display (a.1.trans b.1.symm) (a.2.1.trans b.2.1.symm)
    (by rw [a.1]; exact pr) (by rw [a.2.1]; exact v) (by rw [a.1,a.2.1]; exact .inl pre) pa eq
  rw [a.2.1] at out
  exact out

theorem from_rungs (hr : Lim s r) (all : ∀ j : N M, j < n → recordEq s d t f g r j)
    (lt : j < n) : atRung s d t f g r j := by
  let F (k : N M) := k < n → atRung s d t f g r k
  have dc : D (base M) (fun y => F (asN M y)) := by
    let k := Num.norm (V.root M)
    exact (k.lt (Num.const _)).imp (display_code s.P s.B s.C s.E d t
      (rung_index_code s.P s.L (Num.const r) k) (along_code s.P s.L s.B s.C s.E (V.const d) (V.const f) (Num.const r) k.s)
      (along_code s.P s.L s.B s.C s.E (V.const t) (V.const g) (Num.const r) k.s))
  apply D.ind (r:=F) dc _ _ j lt
  · intro less
    have root := fun x y => (along_exact s.P s.L s.B s.C s.E x y r 0).2.2.2.2.1 rfl
    exact from_rung s hr (all _ less) (no_parent (root _ _) (root _ _))
  intro k ih less
  exact from_rung s hr (all _ less) (inherited_along s hr.1 hr.2 (ih (IU823FO.trans (next k) less)))

end IU4101Chart
