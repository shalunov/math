import IU4101ChartPairCompare
open IU4101Dictionary IU4101DictionaryInitial IU4101ActualRelative IU222FO.ActualRelative
open InvariantsUniversality.Chapter6.InternalJ IU4101ProductRows IU4101Cantor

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



theorem rung_below {a : M.obj} (ha : M.mem a s.P.a) (li : IU4102.lim a) (n : N M) :
    M.mem (IU4101LimitLocation.rung s.L a n) a := by
  obtain ⟨u,h⟩ := (s.trees.spaced.omegaSlots a ha li n.v).mpr n.ok
  rw [rung_read s.trees.ladders h]
  obtain ⟨r,ar,nu⟩ := h
  rcases s.trees.ladders.2 _ _ ar with h|h <;> exact (IU4103.typed h.1 nu).2

variable {p : Real M} {W : WiringData (inner p)} (w : Wired s p W)
variable {R x₀ y₀ a₀ : (inner p).obj}
include w

theorem limit_exact (ax : M.mem ((inclusion p).i a₀) s.P.a)
    (hx : M.mem ((inclusion p).i x₀) s.P.X) (hy : M.mem ((inclusion p).i y₀) s.P.X)
    (earlier : ∀ i, (inner p).mem i a₀ → SlotExact s p R x₀ y₀ i)
    (li : IU4102.lim a₀) (k l : N (inner p)) :
    LimitRule W R a₀ x₀ y₀ k l ↔
      valueClass s.B s.C s.E ((inclusion p).i x₀) ((inclusion p).i a₀) ((inclusion p).number k) =
      valueClass s.B s.C s.E ((inclusion p).i y₀) ((inclusion p).i a₀) ((inclusion p).number l) := by
  let J := inclusion p
  have lim := (J.initial.limAbs a₀).mpr li
  rw [limit_test s ax lim hx hy]
  have step (n : N (inner p)) :
      SlotExact s p R x₀ y₀ (IU4101LimitLocation.rung W.L a₀ n) := by
    apply earlier
    apply (J.initial.mem _ _).mp
    rw [rung_abs s w]
    exact rung_below s ax lim _
  have left := IU4101LimitSlotBorel.raw_path_typed s.P ax lim hx (J.number k)
  have right := IU4101LimitSlotBorel.raw_path_typed s.P ax lim hy (J.number l)
  rw [← path_abs] at left right
  constructor
  · intro f m
    obtain ⟨n,rfl⟩ := J.number_surj m
    obtain ⟨i,j,ki,lj,h⟩ := f n
    have a := (branch_abs s w ax left n i).mp ki
    have b := (branch_abs s w ax right n j).mp lj
    have v := (step n i j).mp h
    rw [rung_abs s w,← a,← b,path_abs,path_abs] at v
    exact v
  · intro f n
    let slot (x : (inner p).obj) (j : N (inner p)) :=
      asN M (IU4101LimitLocation.address s.L s.W (J.i a₀) (J.i (rawPath a₀ x j)) (J.number n))
    obtain ⟨i,ki⟩ := J.number_surj (slot x₀ k)
    obtain ⟨j,lj⟩ := J.number_surj (slot y₀ l)
    refine ⟨i,j,(branch_abs s w ax left n i).mpr ki.symm,
      (branch_abs s w ax right n j).mpr lj.symm,(step n i j).mpr ?_⟩
    unfold slot at ki lj
    rw [rung_abs s w,ki,lj,path_abs,path_abs]
    exact f (J.number n)

theorem rule_exact (ax : M.mem ((inclusion p).i a₀) s.P.a)
    (hx : M.mem ((inclusion p).i x₀) s.P.X) (hy : M.mem ((inclusion p).i y₀) s.P.X)
    (earlier : ∀ i, (inner p).mem i a₀ → SlotExact s p R x₀ y₀ i) (k l : N (inner p)) :
    PairRule W R a₀ x₀ y₀ k l ↔
      valueClass s.B s.C s.E ((inclusion p).i x₀) ((inclusion p).i a₀) ((inclusion p).number k) =
      valueClass s.B s.C s.E ((inclusion p).i y₀) ((inclusion p).i a₀) ((inclusion p).number l) := by
  have base (e : IU4102.void a₀) := zero_test s ax (((inclusion p).initial.voidAbs _).mpr e)
    hx hy ((inclusion p).number k) ((inclusion p).number l)
  constructor
  · intro f
    by_cases z : IU4102.void a₀
    · apply (base z).mpr
      rw [← path_abs,← path_abs,f.1 z]
    by_cases q : ∃ i, IU4102.succ i a₀
    · obtain ⟨i,sc⟩ := q
      exact (next_exact s w ax hx hy earlier sc k l).mp (f.2.1 _ sc)
    exact (limit_exact s w ax hx hy earlier ⟨z,q⟩ k l).mp (f.2.2 ⟨z,q⟩)
  · intro e
    refine ⟨fun z => (inclusion p).initial.one _ _ ?_,
      fun i h => (next_exact s w ax hx hy earlier h k l).mpr e,
      fun l₀ => (limit_exact s w ax hx hy earlier l₀ k l).mpr e⟩
    rw [path_abs,path_abs]
    exact (base z).mp e

end IU4101Chart
