import IU4101ChartLadderBits
open IU4101Dictionary IU4101DictionaryInitial IU4101ActualRelative IU222FO.ActualRelative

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



def box (K : Model.{u}) (X Y : K.obj) := K.power (K.power (K.sUnion (K.pair X Y)))

theorem in_box {X Y : M.obj} (hx : M.mem x X) (hy : M.mem y Y) :
    M.mem (M.ordered x y) (box M X Y) := by
  have ax : M.mem x (M.sUnion (M.pair X Y)) :=
    (M.union_spec _ _).mpr ⟨X,(M.pair_spec _ _ _).mpr (.inl rfl),hx⟩
  have ay : M.mem y (M.sUnion (M.pair X Y)) :=
    (M.union_spec _ _).mpr ⟨Y,(M.pair_spec _ _ _).mpr (.inr rfl),hy⟩
  apply (M.power_spec _ _).mpr
  intro t ht
  apply (M.power_spec _ _).mpr
  intro z hz
  rcases (M.pair_spec _ _ _).mp ht with rfl|rfl
  · rcases (M.pair_spec _ _ _).mp hz with rfl|rfl <;> exact ax
  · rcases (M.pair_spec _ _ _).mp hz with rfl|rfl
    · exact ax
    · exact ay

variable {I : Model.{u}}

def OldPairs (J : Inclusion I M) (X Y : I.obj) (F : M.obj) :=
  ∀ t, M.mem t F → ∃ x y, I.mem x X ∧ I.mem y Y ∧ t = M.ordered (J.i x) (J.i y)

def BinaryD (I : Model.{u}) (R : I.obj → I.obj → Prop) :=
  ∀ {Γ : Type u} {A : Ctx I Γ} {x y : Γ → I.obj}, V A x → V A y → D A (fun t => R (x t) (y t))

theorem old_pairs (J : Inclusion I M) {X Y : I.obj} {F : M.obj}
    (bd : OldPairs J X Y F) {R : I.obj → I.obj → Prop} (d : BinaryD I R)
    (rd : ∀ x y : I.obj, M.atPair F (J.i x) (J.i y) ↔ R x y) :
    ∃ G, I.mem G (I.power (box I X Y)) ∧ J.i G = F := by
  have defn : D (base I) (fun t => ∃ x y, t = I.ordered x y ∧ R x y) := by
    apply D.ex
    apply D.ex
    let x := (V.last (base I)).up
    let y := V.last (base I).up
    exact ((V.root I).up.up.eq (x.ord y)).and (d x y)
  obtain ⟨G,g⟩ := sep (box I X Y) defn
  refine ⟨G,(I.power_spec _ _).mpr (fun t h => ((g t).mp h).1),M.ext _ _ fun t => ?_⟩
  refine (J.initial.down G t).trans ?_
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨_,x,y,rfl,e⟩ := (g v).mp hv
    have pair := J.initial.pairUp ((pair_iff (I.ordered x y) x y).mpr rfl)
    rw [(pair_iff _ _ _).mp pair]
    exact (rd _ _).mpr e
  · intro ht
    obtain ⟨x,y,hx,hy,rfl⟩ := bd t ht
    exact ⟨_,(g _).mpr ⟨in_box hx hy,x,y,rfl,(rd _ _).mp ht⟩,
      (pair_iff _ _ _).mp (J.initial.pairUp ((pair_iff _ _ _).mpr rfl))⟩

theorem old_iff (J : Inclusion I M) {X Y : I.obj} {F : M.obj}
    (bd : OldPairs J X Y F) (G : I.obj) :
    J.i G = F ↔ ∀ t, I.mem t G ↔
      ∃ x y, t = I.ordered x y ∧ M.atPair F (J.i x) (J.i y) := by
  constructor
  · rintro rfl t
    constructor
    · intro ht
      obtain ⟨x,y,_,_,e⟩ := bd _ ((J.initial.mem _ _).mpr ht)
      have q := (pair_iff _ _ _).mp (J.initial.pairUp ((pair_iff (I.ordered x y) x y).mpr rfl))
      exact ⟨x,y,J.initial.one _ _ (e.trans q.symm), by unfold Sets.atPair; rw [← e]; exact (J.initial.mem _ _).mpr ht⟩
    · rintro ⟨x,y,rfl,h⟩
      exact (val_iff _ _ _).mp ((J.initial.valAbs _ _ _).mp ((val_iff _ _ _).mpr h))
  · intro h
    apply M.ext
    intro t
    refine (J.initial.down G t).trans ?_
    constructor
    · rintro ⟨v,hv,rfl⟩
      obtain ⟨x,y,rfl,a⟩ := (h v).mp hv
      rw [(pair_iff _ _ _).mp (J.initial.pairUp ((pair_iff _ _ _).mpr rfl))]
      exact a
    · intro ht
      obtain ⟨x,y,hx,hy,rfl⟩ := bd t ht
      exact ⟨_,(h _).mpr ⟨x,y,rfl,ht⟩,
        (pair_iff _ _ _).mp (J.initial.pairUp ((pair_iff _ _ _).mpr rfl))⟩

end IU4101Chart
