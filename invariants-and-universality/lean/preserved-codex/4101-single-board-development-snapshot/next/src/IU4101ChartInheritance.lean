import IU4101ChartLineage
open IU4101EarlySemanticChain IU4101SemanticSuccessor IU4101ParentedSuccessorReadout
open IU4101LimitLocation IU4101LimitSemanticSplice IU4101BottomOrdinalWire IU4101ZeroPrefix
open IU4101MarkerOwnership IU4101SuccessorDigits IU4101CanonicalObservations IU4101CanonicalRawPoint
open IU4101ParentedValueBank IU4101ActualSuccessorNOR IU4101CanonicalPaths IU4101CanonicalLimitRoster
open IU4101ParentWordLift
open IU4101SuccessorAlphabet IU4101RenderedRestrictionWords IU4101PhysicalRecordRestriction IU4101PhysicalLookupJoin IU4101UpperRenderedWord IU4101Lock
open IU4101RenderVectors IU4101PhysicalLabelWord IU4101RecordKeyFilter IU4101RestrictionSemanticCongruence
open IU4101PhysicalKeyBorel IU4101SuccessorRecords IU4101PhysicalPacketRoster IU4101RankLabelledDemands
open IU4101ActualAddressDepth IU4101AddressedPacket IU4101PhysicalConeAction IU4101SubtreeWordSwap IU4101FiniteTreeExtension
open IU4101FrozenAncestors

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


variable {i v w : M.obj} {u : N M}

def elevated (s : Setting M) (u r a : N M) :=
  tab (lo a) (fun j => liftName s.P u r (look a j))

theorem higher_cross (au : active s.P u) (ar : active s.P r) (le : IU4102.le (rank s.P.I u) (rank s.P.I r)) :
    Cross s.P s.B s.C s.E d t r (elevated s u r a) (elevated s u r b) ↔
      Cross s.P s.B s.C s.E d t u a b := by
  have f (z : N M) : Inside (fun j => liftName s.P u r (look z j)) :=
    graph_exists (lift_name_code s.P (Num.const _) (Num.const _) ((Num.const z).look (Num.norm (V.root M))))
  unfold Cross elevated
  rw [lo_tab,lo_tab]
  refine and_congr_right (fun len => forall_congr' (fun j => forall_congr' (fun lt => ?_)))
  rw [look_tab (f a) lt,look_tab (f b) (len ▸ lt)]
  exact cross_lift s.trees.height au ar le

theorem parent_readout (va : M.mem v s.P.a) (pr : IU4102.succ i v) (wv : M.mem w v)
    (p : PhysicalParent M.omega s.P.a s.L s.W v k.v w n.v)
    (q : PhysicalParent M.omega s.P.a s.L s.W v l.v w m.v) :
    (parentLabel (full s d v k) = parentLabel (full s t v l) ∧
     Cross s.P s.B s.C s.E d t (rRank (full s d v k)) (liftedParent s.P (full s d v k))
       (liftedParent s.P (full s t v l))) ↔ SameView (bookOf s h) d t w n m := by
  have wa := s.trees.height.1 _ va _ wv
  obtain ⟨_,_,_,_,cw⟩ := depth_of_parent s p
  obtain ⟨y,su⟩ := tripleRankIsSucc s.P.H s.P.hw s.zero (s.allocation _ _ _ cw)
  have le : IU4102.le (rank s.P.I (rankIndex s.P w)) (rank s.P.I (rankIndex s.P v)) := by
    rw [(rank_index_actual wa).1,(rank_index_actual va).1]
    exact .inl wv
  rw [successor_display s h su]
  simp only [parentLabel,liftedParent,parentWord,parentRank,packet_parent s d p,packet_parent s t q,
    parentFrom,lo_cp,hi_cp,(full_ranks s va pr d k).2,(full_ranks s va pr t l).2,
    (full_ranks s wa su d n).2,(full_ranks s wa su t m).2]
  exact and_congr Iff.rfl (higher_cross s (rank_index_actual wa).2 (rank_index_actual va).2 le)

theorem ancestry_forward (e : Earlier s h d t v) (pr : IU4102.succ i v)
    (same : SameView (bookOf s h) d t v k l) : carries s h d t v (read M s.T v) k l := by
  intro w wv n pn
  have p := (parent_real s e.here pr _ _ _).mp pn
  obtain ⟨m,q⟩ := sibling_parent s p l
  have g := full_related s h e pr same
  have nzp : lo (parentPart (full s d v k)) ≠ 0 := by
    rw [packet_parent s d p,parentFrom,lo_cp]
    exact IU823FO.nz
  exact ⟨m,(parent_real s e.here pr _ _ _).mpr q,(parent_readout s h e.here pr wv p q).mp
    ⟨(g.shape.optional nzp).1,g.parent nzp⟩⟩

theorem successor_forward (act : Actual s h D₀) (e : Earlier s h d t v) (pr : IU4102.succ i v)
    (same : SameView (bookOf s h) d t v k l) :
    item (bookOf s h) d v k = item (bookOf s h) t v l :=
  (successor_item s h act e pr k l).mpr ⟨lookup_forward s h e pr same,ancestry_forward s h e pr same,
    ancestry_forward s h (swap_earlier s h e) pr (swap_view _ same)⟩

end IU4101Chart
