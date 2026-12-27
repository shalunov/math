import IU4101ChartLookup
open IU4101EarlySemanticChain IU4101SemanticSuccessor IU4101ParentedSuccessorReadout
open IU4101LimitLocation IU4101LimitSemanticSplice IU4101BottomOrdinalWire IU4101ZeroPrefix
open IU4101MarkerOwnership IU4101SuccessorDigits IU4101CanonicalObservations IU4101CanonicalRawPoint
open IU4101ParentedValueBank IU4101ActualSuccessorNOR IU4101CanonicalPaths IU4101CanonicalLimitRoster
open IU4101ParentWordLift
open IU4101SuccessorAlphabet IU4101RenderedRestrictionWords IU4101PhysicalRecordRestriction IU4101PhysicalLookupJoin IU4101UpperRenderedWord IU4101Lock
open IU4101RenderVectors IU4101PhysicalLabelWord IU4101RecordKeyFilter IU4101RestrictionSemanticCongruence
open IU4101PhysicalKeyBorel IU4101SuccessorRecords IU4101PhysicalPacketRoster IU4101RankLabelledDemands
open IU4101FrozenAncestors IU4101ActualAddressDepth IU4101AddressedPacket IU4101PhysicalConeAction IU4101SubtreeWordSwap IU4101FiniteTreeExtension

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


variable {i v w u : M.obj}

theorem parent_real (va : M.mem v s.P.a) (pr : IU4102.succ i v) (k n : N M) (w : M.obj) :
    ParentCoord (read M s.T v) k.v w n.v ↔ PhysicalParent M.omega s.P.a s.L s.W v k.v w n.v := by
  obtain ⟨_,_,_,_,_,_,_,diag⟩ := s.diagram
  exact diag.parents _ _ _ _ _ (plane_at s va pr)

theorem depth_of_parent (p : PhysicalParent M.omega s.P.a s.L s.W v k.v w n.v) :
    ∃ u, M.mem u s.P.a ∧ ∃ j : N M, IU4102.rel s.L u (S j).v v ∧ IU4102.rel s.L u j.v w := by
  obtain ⟨_,e,_,_,_,_,⟨u,ua,_,ew,ef,tf,te⟩,_⟩ := p
  let j : N M := ⟨e,ew⟩
  exact ⟨u,ua,j,(IU4103.succEq s.P.H ef (original_succ j)) ▸ tf,te⟩

theorem parent_slot (ua : M.mem u s.P.a) (cv : IU4102.rel s.L u (S j).v v)
    (cw : IU4102.rel s.L u j.v w)
    (p : PhysicalParent M.omega s.P.a s.L s.W v k.v w n.v) :
    slotWord s.W w n = initial (slotWord s.W v k) (S j) := by
  obtain ⟨_,_,pin⟩ := read_physical_parent s.trees ua cv p
  obtain ⟨c,wc,_,_,inj⟩ := s.trees.words.slots u j.v w (S j).v ua cw (original_succ j)
  have q := (slot_word_read s.trees ua cw n).2
  rw [word_bank_read s.trees.words wc] at pin q
  exact inj _ _ _ q pin

theorem packet_parent (d : M.obj) (p : PhysicalParent M.omega s.P.a s.L s.W v k.v w n.v) :
    parentPart (full s d v k) = parentFrom s.P (full s d w n) := by
  obtain ⟨u,ua,j,cv,cw⟩ := depth_of_parent s p
  have eq := parent_slot s ua cv cw p
  have g := (slot_word_read s.trees ua cv k).1
  have act := along_eq_on_reads s.P s.L s.B s.C s.E d _ _ (rankIndex s.P u) _
    (initial_read g (le_of_lt (next (S j)))).2
  unfold full
  rw [all_packet_addressed s.trees ua cv,all_packet_addressed s.trees ua cw,eq,act]
  rw [along_succ,alongStep,ite_eq_right (sn j)]
  exact (packet_at_fields _ _ _ _ _ _ _ _).2.2.1

theorem sibling_parent (p : PhysicalParent M.omega s.P.a s.L s.W v k.v w n.v) (l : N M) :
    ∃ m : N M, PhysicalParent M.omega s.P.a s.L s.W v l.v w m.v := by
  obtain ⟨u,ua,j,cv,cw⟩ := depth_of_parent s p
  obtain ⟨a,r,m,e,cr,_,pm⟩ := exact_parent_exists s.trees ua (S j) cv l (sn j)
  have ja : j = a := by simpa only [pred_s] using congrArg pred e
  subst a
  exact ⟨m,ladderRankUnique s.trees.ladders cr cw ▸ pm⟩

end IU4101Chart
