import IU4101ChartWindows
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

abbrev chosen (s : Setting M) (d : M.obj) (r : N M) (w : M.obj) (k : N M) :=
  IU4101LimitAlphabet.readName s.P s.B s.C s.E d r (read M w k.v)

abbrev digits (s : Setting M) (d : M.obj) (r : N M) (w : M.obj) (k j : N M) :=
  digitAt s.P s.L s.W s.B s.C s.E d r (chosen s d r w k) j

theorem stripe_iff (hr : Lim s r) (hw : Word (Alphabet s.P s.B s.C s.E d r) n w)
    (hy : Word (Alphabet s.P s.B s.C s.E t r) n y') (kn : k < n) (i : N M) :
    Cross s.P s.B s.C s.E d t (rungIndex s.P s.L r i) (stripe s d r i w k) (stripe s t r i y' k) ↔
      ∀ j : N M, j < i → digits s d r w k j = digits s t r y' k j := by
  obtain ⟨_,_,_,_,_,_,_,diag⟩ := s.diagram
  have safe (j : N M) (lt : j < i) := le_of_lt lt
  have a := prefix_block_exact s.trees.height s.trees.ladders diag (D:=d) hr.1 hr.2
    (read_name_spec hr.1 hr.2 (hw.2 k.v kn)).1.1 safe
  have b := prefix_block_exact s.trees.height s.trees.ladders diag (D:=t) hr.1 hr.2
    (read_name_spec hr.1 hr.2 (hy.2 k.v kn)).1.1 safe
  unfold Cross stripe letterBlock
  rw [a.1,b.1,and_iff_right rfl]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro lt
  obtain ⟨x,ox,hx⟩ := a.2 j lt
  obtain ⟨y,oy,hy'⟩ := b.2 j lt
  unfold digits chosen
  rw [hx,hy',ox,oy]
  exact cross_lift s.trees.height (IU4101Lock.rung_info s hr.1 hr.2 j).1
    (IU4101Lock.rung_info s hr.1 hr.2 i).1 (rung_mono s.trees.height s.trees.ladders diag hr.1 hr.2 (le_of_lt lt))

abbrev tagList (s : Setting M) (d : M.obj) (r n : N M) (w : M.obj) := tags s.P s.B s.C s.E d r n w

theorem streams (hr : Lim s r) (hd : M.mem d s.P.X) (ht : M.mem t s.P.X)
    (hw : Word (Alphabet s.P s.B s.C s.E d r) n w) (hy : Word (Alphabet s.P s.B s.C s.E t r) n y')
    (m : N M) :
    (tagList s d r n w = tagList s t r n y' ∧ ∀ i : N M, m ≤ i →
      Cross s.P s.B s.C s.E d t (rungIndex s.P s.L r i) (msg s d r i n w) (msg s t r i n y')) ↔ w = y' := by
  have eq (k : N M) (lt : k < n) :
      (IU4101LimitAlphabet.tag (chosen s d r w k) = IU4101LimitAlphabet.tag (chosen s t r y' k) ∧
        ∀ j, digits s d r w k j = digits s t r y' k j) ↔ read M w k.v = read M y' k.v := by
    have a := (read_name_spec hr.1 hr.2 (hw.2 k.v lt)).1
    have b := (read_name_spec hr.1 hr.2 (hy.2 k.v lt)).1
    refine (limit_profile s hr hd ht a.1 b.1).trans ?_
    exact ⟨fun z => a.2.trans (z.trans b.2.symm),fun z => a.2.symm.trans (z.trans b.2)⟩
  constructor
  · rintro ⟨te,all⟩
    apply IU311Internal.On.ext hw.1 hy.1
    intro x xw
    let k : N M := ⟨x,IU311Internal.bounded_nat _ _ xw⟩
    apply (eq k xw).mp
    constructor
    · have z := congrArg (fun a => look a k) te
      unfold tagList at z
      rw [tags_read (j:=k) xw,tags_read (j:=k) xw] at z
      exact z
    intro j
    obtain ⟨i,mi,ji⟩ := some_stage m j
    exact (stripe_iff s hr hw hy (show k < n from xw) i).mp
      ((message_iff s d t r i n w y').mp (all i mi) _ xw) _ ji
  intro same
  have z (k : N M) (lt : k < n) := (eq k lt).mpr (congrArg (fun q => read M q k.v) same)
  constructor
  · unfold tagList tags
    apply tab_congr_inside
    · exact fun j => IU4101LimitAlphabet.tag_code (read_name_code s.P s.B s.C s.E (V.const d) (Num.const r)
        ((V.const w).rd j.v))
    · exact fun j => IU4101LimitAlphabet.tag_code (read_name_code s.P s.B s.C s.E (V.const t) (Num.const r)
        ((V.const y').rd j.v))
    exact fun k lt => (z k lt).1
  intro i _
  exact (message_iff s d t r i n w y').mpr (fun k lt => (stripe_iff s hr hw hy lt i).mpr
    (fun j _ => (z k lt).2 j))

end IU4101Chart
