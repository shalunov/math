import IU4101ChartPairStep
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



variable {p : Real M}

theorem twin_iff (J : Inclusion (inner p) M)
    {U V : N (inner p) → Prop} {R : N (inner p) → N (inner p) → Prop}
    {U' V' : N M → Prop} {f g : N M → M.obj} {X Y : M.obj}
    (xu : ∀ z, M.mem z X ↔ ∃ k, U' k ∧ z = f k)
    (yv : ∀ z, M.mem z Y ↔ ∃ l, V' l ∧ z = g l)
    (u : ∀ k, U k ↔ U' (J.number k)) (v : ∀ l, V l ↔ V' (J.number l))
    (r : ∀ k l, R k l ↔ f (J.number k) = g (J.number l)) :
    Twin U V R ↔ X = Y := by
  constructor
  · rintro ⟨fwd,back⟩
    apply M.ext
    intro z
    rw [xu,yv]
    constructor
    · rintro ⟨k,hk,rfl⟩
      obtain ⟨i,rfl⟩ := J.number_surj k
      obtain ⟨j,hj,e⟩ := fwd i ((u i).mpr hk)
      exact ⟨_,(v _).mp hj,(r _ _).mp e⟩
    · rintro ⟨l,hl,rfl⟩
      obtain ⟨j,rfl⟩ := J.number_surj l
      obtain ⟨i,hi,e⟩ := back j ((v j).mpr hl)
      exact ⟨_,(u _).mp hi,((r _ _).mp e).symm⟩
  · rintro rfl
    constructor
    · intro k hk
      obtain ⟨l,hl,e⟩ := (yv _).mp ((xu _).mpr ⟨_,(u k).mp hk,rfl⟩)
      obtain ⟨j,rfl⟩ := J.number_surj l
      exact ⟨_,(v j).mpr hl,(r k j).mpr e⟩
    · intro l hl
      obtain ⟨k,hk,e⟩ := (xu _).mp ((yv _).mpr ⟨_,(v l).mp hl,rfl⟩)
      obtain ⟨i,rfl⟩ := J.number_surj k
      exact ⟨_,(u i).mpr hk,(r i l).mpr e.symm⟩

def SlotExact (p : Real M) (R x y a : (inner p).obj) :=
  ∀ k l, Link R a k l ↔
    valueClass s.B s.C s.E ((inclusion p).i x) ((inclusion p).i a) ((inclusion p).number k) =
    valueClass s.B s.C s.E ((inclusion p).i y) ((inclusion p).i a) ((inclusion p).number l)

theorem path_abs (x a : (inner p).obj) (k : N (inner p)) :
    (inclusion p).i (rawPath a x k) =
      rawPath ((inclusion p).i a) ((inclusion p).i x) ((inclusion p).number k) := by
  unfold rawPath
  rw [(inclusion p).object_read,(inclusion p).object_read]
  rfl

variable {W : WiringData (inner p)} (w : Wired s p W)
variable {R x₀ y₀ a₀ : (inner p).obj}
include w
theorem next_exact (ax : M.mem ((inclusion p).i a₀) s.P.a)
    (hx : M.mem ((inclusion p).i x₀) s.P.X) (hy : M.mem ((inclusion p).i y₀) s.P.X)
    (earlier : ∀ i, (inner p).mem i a₀ → SlotExact s p R x₀ y₀ i)
    {i : (inner p).obj} (sc : IU4102.succ i a₀) (k l : N (inner p)) :
    NextRule W R a₀ i x₀ y₀ k l ↔
      valueClass s.B s.C s.E ((inclusion p).i x₀) ((inclusion p).i a₀) ((inclusion p).number k) =
      valueClass s.B s.C s.E ((inclusion p).i y₀) ((inclusion p).i a₀) ((inclusion p).number l) := by
  let J := inclusion p
  have sc' := (J.initial.succAbs _ _).mpr sc
  rw [successor_test s ax sc' (plane_at s ax sc') hx hy]
  refine and_congr ?_ ?_
  · have seen (x : (inner p).obj) (k n : N (inner p)) :
        (inner p).mem n.v (rawPath a₀ x k) ↔
        M.mem (J.number n).v (rawPath (J.i a₀) (J.i x) (J.number k)) := by
      rw [← path_abs]
      exact (J.initial.mem _ _).symm
    exact twin_iff J
      (selected_membership (bank s (J.i i)) (J.i x₀) (rawPath (J.i a₀) (J.i x₀) (J.number k)))
      (selected_membership (bank s (J.i i)) (J.i y₀) (rawPath (J.i a₀) (J.i y₀) (J.number l)))
      (seen x₀ k) (seen y₀ l) (earlier i (IU4103.succMem sc))
  · let Z := IU823FO.read M s.T (J.i a₀)
    have each (b : (inner p).obj) (ba : (inner p).mem b a₀) :
        Twin (Ancestry W a₀ k b) (Ancestry W a₀ l b) (Link R b) ↔
        ancestors s (J.i x₀) Z (J.i b) (J.number k) = ancestors s (J.i y₀) Z (J.i b) (J.number l) :=
      twin_iff J (parent_set_mem (bank s (J.i b)) Z (J.i b) (J.i x₀) (J.number k))
        (parent_set_mem (bank s (J.i b)) Z (J.i b) (J.i y₀) (J.number l))
        (ancestry_abs s w ax ba k) (ancestry_abs s w ax ba l) (earlier b ba)
    constructor
    · intro f u hu
      obtain ⟨b,ba,rfl⟩ := (J.initial.down _ _).mp hu
      exact (each _ ba).mp (f b ba)
    · exact fun f b ba => (each _ ba).mpr (f _ ((J.initial.mem _ _).mpr ba))

end IU4101Chart
