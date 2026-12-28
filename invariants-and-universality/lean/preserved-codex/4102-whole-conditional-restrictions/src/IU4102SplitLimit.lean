import IU4102SplitGround

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101FiniteBasis IU4101SignedBasis IU4101SingleMatching
open IU4101OrdinalAlphabet IU4101PhysicalEdgeRows IU4101MatchingCertificate
open IU4101SingleTreeDock IU4101TemporaryTreeCompletion IU4101FiniteTreeExtension IU4101ClosedShapeCode
open IU4101NumericBorel IU4101CoreRequestSequence IU4101SignedDemandRoster IU4101SortedDemandClosure IU4101Fusion IU4101Lock IU4102.Native Classical
noncomputable section
namespace IU4102Physical
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 18000000
set_option maxRecDepth 14000
variable {I z o e N₀ X Y Z U V₀ V₁ D₀ D₁ x y z₀ k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ : M.obj}
variable {w v t d r n l m : N M}
open IU4101LimitActualPath IU4101FrozenAncestors IU4101ClosedPathFreeze IU4101ContinuationDenseLean
open IU4101PhysicalFreeze IU4101TwoSortStage IU4101LimitLocation
open IU4102PreparedSplit IU4101CanonicalRawPoint IU4101Chart IU4101LookupPoolAlignment
variable {s : Setting M} {R T a b A₀ A₁ U₀ U₁ Y₀ Y₁ d₀ d₁ : M.obj}
variable {θ F₀ t' u' v' h' S' J D p f B : M.obj}
variable {n₀ n₁ w₀ w₁ : N M}
variable {l' m' b₀ b₁ : N M}
open IU4101OrderedNumericWords IU4101PhysicalPacketRoster IU4101RankLabelledDemands IU4101LookupBank
open IU4101PhysicalLookupJoin IU4101MarkerSpine IU4101RecordKeyFilter
variable {H : M.obj} {template δ label part cap val' V' : N M}
variable (s : Setting M) (h : Batch M)
open IU4101BottomBoard IU4101AlignedBottomFresh IU4101BottomWords IU4101CanonicalBottomBank
open IU4101CanonicalBottomMatches IU4101BottomPhysicalPlacement IU4101ZeroPrefix
open IU4101LimitFreshSlot IU4101CanonicalLimitPacket IU4101CanonicalPaths IU4101CanonicalLimitRoster
open IU4101LimitEndpointPlacement IU4101PhysicalWordSemantics IU4101PhysicalLabelWord
open IU4101PhysicalRecordRestriction IU4101RenderedRestrictionWords IU4101ActualMixedChild
open IU4101FreshScalar IU4101MixedPhysicalPlacement IU4101MixedTemplate IU4101PhysicalInteger
open IU4101CanonicalDemandTransfer IU4101FirstSuccessorRestriction IU4101UpperSemanticPlacement
open IU4101PhysicalCandidate IU4101ActualSuccessorNOR IU4101OrdinalWords
open IU4101RecordPayloadIdentity IU4101MarkerOwnership IU4101SuccessorRecords
set_option maxHeartbeats 87000000
set_option maxRecDepth 22000

open IU4101LimitMarkerDigits IU4101FreeSlotAction

theorem splitLimit (act : Actual s h D₀)
    (e : Earlier s h d₀ d₁ (rank s.P.I r)) (ki : IU4102.succ (rank s.P.I r) i)
    (hy : M.mem Y s.P.X) (sh : Shape s w) (sv : Shape s v) (ar : active s.P r)
    (mixed : MixedTable s h d₀ d₁ (rank s.P.I r) i (shared (bookOf s h) d₀ d₁ (rank s.P.I r))
      w v Y Z l l')
    (extra : Over s (shared (bookOf s h) d₀ d₁ (rank s.P.I r)) d₀ (rank s.P.I r) δ)
    (li : IU4102.lim (rank s.P.I r)) (rs : Rungs s.P s.L s.W Y n w r l) (b₀ : N M) :
    SplitFit s h d₀ d₁ Y Z n w v r b₀ l l' δ := by
  obtain ⟨W,good,run⟩ := mixed
  obtain ⟨pref,_,lift⟩ := inverse_prefix s hy sh ar li rs
  let packets := oldPackets s.P s.L s.B s.C s.E d₀ r pref
  let free := append δ W
  let X := endpointWord s.P s.L r packets free
  obtain ⟨free',uv⟩ := sharedCopy s h (within_append s extra good)
  obtain ⟨b,_,_,old⟩ := copy_history s h ⟨ar,li⟩ e.below pref
  rw [rank_index_read ar] at uv
  have cross := cross_append old uv
  let cap := limitCap s.P s.L s.W s.B s.C s.E d₀ r w
  have none (j : N M) (ht : j < lo (cp (0 : N M) 0)) : False := lt0 j ((lo_cp (0 : N M) 0) ▸ ht)
  have test : Cross s.P s.B s.C s.E d₀ d₁ (rankIndex s.P (rank s.P.I r)) X
      (endpointWord s.P s.L r (oldPackets s.P s.L s.B s.C s.E d₁ r b) free') := by
    rw [rank_index_read ar]
    exact cross
  obtain ⟨m,_,big,_,obs,obs'⟩ := run _ _ test (fun _ o => occurs_append s (occurs_append s o))
    (endpointLabelBody packets free) 0 cap r (cp 0 0) (adjDifferent s ar ki)
    (fun _ _ h => (none _ h).elim) (fun _ h => (none _ h).elim)
  obtain ⟨k,eq,fresh⟩ := fresh_limit_slot s.trees s.zero s.allocation ar li
    (pref:=pref) (free:=free) big
  have path := (canonical_limit_paths (T:=s.T) (B:=s.B) (C:=s.C) (E:=s.E) (D:=d₀)
    act.raw h.table s.trees s.zero s.allocation (active_mem ar) li).1 k
  rw [rank_index_read ar,eq] at path
  have branchOK := actual_canonical_branch (B:=s.B) (C:=s.C) (E:=s.E) (D:=d₀)
    s.trees s.zero s.allocation ar li pref m free
  have ready : Vertex s.P s.L s.W (prepared (bookOf s h) d₀) Y n w r k l := by
    refine ⟨fresh,fun g => (li.1 g).elim,?_⟩
    dsimp only [prepared,bookOf]
    rw [path]
    exact fun _ => lift _ branchOK.1 branchOK.2.1
  have alias' := path_alias s e.left ar li eq
  have fromView : term (bookOf s h) d₀ (rank s.P.I r) k =
      limitViewAt s.P s.L s.W s.B s.C s.E d₀ r k := by
    dsimp only [term,bookOf,IU4101CanonicalRawPoint.lowerView]
    rw [ite_eq_right li.1,ite_eq_left li,rank_index_read ar]
  have no : unaddressed s.P.a s.L (rank s.P.I r) := by
    rintro ⟨_,_,_,ni⟩
    exact li.2 (tripleRankIsSucc s.P.H s.P.hw s.zero (s.allocation _ _ _ ni))
  refine splitFinish s h act e ki sh sv ar (free_siblings s no b₀.v k.v) ready
    (fun _ _ _ pr => (li.2 ⟨_,pr⟩).elim) ?_ ?_ cross
    (fun _ o => occurs_append s (occurs_left s o)) obs obs'
  · rw [fromView]
    exact alias'.1.trans (lo_cp _ _)
  rw [fromView]
  have sem := alias'.2
  rw [show hi (IU4101CanonicalLimitPacket.view s.P s.L s.B s.C s.E d₀ r pref m free) = X
    from hi_cp _ _] at sem
  exact sem

#print axioms splitLimit
end IU4102Physical
