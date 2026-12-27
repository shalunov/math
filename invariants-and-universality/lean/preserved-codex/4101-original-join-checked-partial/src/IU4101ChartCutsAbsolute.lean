import IU4101ChartPairGraph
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



variable {p : Real M} {W : WiringData (inner p)} (w : Wired s p W)
variable {α X R : (inner p).obj}
include w

theorem rank_abs (height : (inclusion p).i α = s.P.a) (ord : IU4102.ord α)
    {a x y : (inner p).obj} (ax : (inner p).mem a α)
    (hx : M.mem ((inclusion p).i x) s.P.X) (hy : M.mem ((inclusion p).i y) s.P.X) :
    IU4102.rel s.J ((inclusion p).i a) ((inclusion p).i x) ((inclusion p).i y) ↔
      PairAgree W α a x y := by
  let J := inclusion p
  obtain ⟨_,_,_,_,_,_,_,diag⟩ := s.diagram
  have lt : M.mem (J.i a) s.P.a := height ▸ (J.initial.mem _ _).mpr ax
  rw [physical_rank_iff (P:=s.P) diag s.tower s.trees hx hy lt]
  constructor
  · rintro ⟨f,g⟩
    obtain ⟨F,trace⟩ := trace_exists (inner_zf p) W ord x y
    have e := all_pairs s w height hx hy trace a ax
    refine ⟨F,trace,?_,?_⟩
    · intro k _
      obtain ⟨l,h⟩ := f (J.number k)
      obtain ⟨j,rfl⟩ := J.number_surj l
      exact ⟨j,trivial,(e k j).mpr h⟩
    · intro l _
      obtain ⟨k,h⟩ := g (J.number l)
      obtain ⟨i,rfl⟩ := J.number_surj k
      exact ⟨i,trivial,(e i l).mpr h.symm⟩
  · rintro ⟨F,trace,f,g⟩
    have e := all_pairs s w height hx hy trace a ax
    constructor
    · intro k
      obtain ⟨i,rfl⟩ := J.number_surj k
      obtain ⟨j,_,h⟩ := f i trivial
      exact ⟨_,(e _ _).mp h⟩
    · intro l
      obtain ⟨j,rfl⟩ := J.number_surj l
      obtain ⟨i,_,h⟩ := g j trivial
      exact ⟨_,((e _ _).mp h).symm⟩

theorem cuts_abs (height : (inclusion p).i α = s.P.a) (ord : IU4102.ord α)
    (ranks : Ranks W α X R) (input : ∀ x, (inner p).mem x X → M.mem ((inclusion p).i x) s.P.X)
    {b : (inner p).obj} (le : IU4102.le b α) (x y : (inner p).obj)
    (hx : (inner p).mem x X) (hy : (inner p).mem y X) :
    IU4102.meet s.J ((inclusion p).i b) ((inclusion p).i x) ((inclusion p).i y) ↔
      IU4102.meet R b x y := by
  have cut (a : (inner p).obj) (ha : (inner p).mem a b) :
      IU4102.rel s.J ((inclusion p).i a) ((inclusion p).i x) ((inclusion p).i y) ↔
      IU4102.rel R a x y := by
    have ax := IU4103.subOfLe ord le _ ha
    rw [ranks.2 a x y ax,and_iff_right hx,and_iff_right hy]
    exact rank_abs s w height ord ax (input _ hx) (input _ hy)
  constructor
  · intro m a ha
    exact (cut a ha).mp (m _ (((inclusion p).initial.mem _ _).mpr ha))
  · intro m u hu
    obtain ⟨a,ha,rfl⟩ := ((inclusion p).initial.down b u).mp hu
    exact (cut a ha).mpr (m _ ha)

end IU4101Chart
