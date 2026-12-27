import IU4101ChartVariations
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


variable {i v : M.obj}

theorem successor_screen (ar : active s.P r) (pre : IU4102.succ i (rank s.P.I r))
    (w : N M) : Screens s h d r w := by
  obtain ⟨par,f,assign⟩ := some_assignment (d:=d) s ar
  have fs := word_at_spec s.P s.B s.C s.E d r w
  obtain ⟨x,fx,eq⟩ := first_for_record (no_triples_record (s:=beforeRank s.P r) fs.1 0)
  have fields := op_inj (op_inj eq).2
  have len := N.ext (op_inj fields.1).1
  have wd := (op_inj fields.1).2
  have nr := N.ext (op_inj fields.2).1
  let a := IU4101PhysicalPacketRoster.packet (beforeRank s.P r) r par x
  refine ⟨physicalWord s.P a,⟨hi (physicalLabel a),0,?_⟩,?_⟩
  · intro m _
    obtain ⟨j,ej⟩ := assign x fx m
    have nz : ¬ IU4102.void (rank s.P.I r) := fun z => z _ (IU4103.succMem pre)
    have nl : ¬ IU4102.lim (rank s.P.I r) := fun z => z.2 ⟨i,pre⟩
    refine ⟨f j,?_⟩
    dsimp only [term,bookOf,IU4101CanonicalRawPoint.lowerView]
    rw [ite_eq_right nz,ite_eq_right nl,ej,lo_cp,hi_cp,word_vary,label_vary]
    exact ⟨rfl,rfl,fun _ _ => rfl⟩
  intro y o
  have mainEq : main a = lo (hi x) := by
    simp only [a,main,recordPart,IU4101RenderedRestrictionWords.datum,IU4101PhysicalPacketRoster.packet,hi_cp]
  have empty : lo (triples a) = 0 := by
    simpa only [a,triples,recordPart,IU4101RenderedRestrictionWords.datum,
      IU4101PhysicalPacketRoster.packet,hi_cp] using nr.symm
  have sem : SemanticWord s.P s.B s.C s.E d r (main a) w := by
    rw [mainEq]
    refine ⟨len.symm,?_⟩
    intro j lt
    have q := fs.2 j.v (show j < lo w from len.symm ▸ lt)
    rw [wd,(word_at_spec _ _ _ _ _ _ _).2 j.v lt,asN_v] at q
    exact q
  have hit := occurs_semantic s sem o
  rw [physicalWord,empty,word_prefix_zero,initialWord]
  split
  · exact hit
  exact occurs_append s hit

theorem screens (act : Actual s h D₀) (hd : M.mem d s.P.X) (ar : active s.P r)
    (w : N M) : Screens s h d r w := by
  by_cases z : IU4102.void (rank s.P.I r)
  · exact bottom_screen s h act hd ar z w
  by_cases p : ∃ i, IU4102.succ i (rank s.P.I r)
  · obtain ⟨i,p⟩ := p
    exact successor_screen s h ar p w
  exact limit_screen s h hd ar ⟨z,p⟩ w

def Agreed (s : Setting M) (d t i v : M.obj) (k l U V' : N M) :=
  Cross s.P s.B s.C s.E d t (rankIndex s.P i) U V' ∧ trial s d v k U = trial s t v l V'

theorem rich (act : Actual s h D₀) (e : Earlier s h d t v) (pr : IU4102.succ i v)
    (ans : lookups s h d t i v k l) (w : N M) :
    ∃ U V', Agreed s d t i v k l U V' ∧ ∀ x, Occurs s d (rankIndex s.P i) w x → Occurs s d (rankIndex s.P i) U x := by
  have iv := IU4103.succMem pr
  have ia := s.trees.height.1 _ e.here _ iv
  have yes := screens s h act e.left (rank_index_actual ia).2 w
  unfold Screens at yes
  rw [(rank_index_actual ia).1] at yes
  obtain ⟨U,flex,all⟩ := yes
  obtain ⟨V',test⟩ := copied_free s (d:=d) (t:=t) (r:=rankIndex s.P i) (e.below i iv) U
  exact ⟨U,V',⟨test,exact_trial s h act e pr ans flex test⟩,all⟩

end IU4101Chart
