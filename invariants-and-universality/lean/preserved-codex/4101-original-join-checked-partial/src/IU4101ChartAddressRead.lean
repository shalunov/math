import IU4101ChartAddressBook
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
variable {a u : (inner p).obj}
include w

theorem name_number (ax : M.mem ((inclusion p).i a) s.P.a) :
    ∃ i, Names W.E W.G a i := by
  obtain ⟨n,k⟩ := key_at s (.inl ax)
  obtain ⟨i,rfl⟩ := (inclusion p).number_surj n
  exact ⟨i,(w.names a i).mpr k⟩

theorem ancestry_abs (ax : M.mem ((inclusion p).i a) s.P.a) (ua : (inner p).mem u a)
    (k n : N (inner p)) :
    Ancestry W a k u n ↔ ParentCoord (IU823FO.read M s.T ((inclusion p).i a))
      ((inclusion p).number k).v ((inclusion p).i u) ((inclusion p).number n).v := by
  let J := inclusion p
  have read (i j : N (inner p)) :
      (inner p).mem (cp 0 (cp i (cp k (cp j n)))).v W.q.v ↔
        ParentBit s (J.number i) (J.number k) (J.number j) (J.number n) := by
    refine (J.initial.mem _ _).symm.trans ?_
    change M.mem (J.number _).v (J.real W.q).v ↔ _
    rw [J.cp_abs,J.number_zero,J.cp_abs,J.cp_abs,J.cp_abs]
    exact w.bits.1 _ _ _ _
  constructor
  · rintro ⟨i,j,ai,uj,bit⟩
    obtain ⟨x,y,xi,yj,h⟩ := (read _ _).mp bit
    rwa [key_obj s xi ((w.names _ _).mp ai),key_obj s yj ((w.names _ _).mp uj)] at h
  · intro e
    obtain ⟨i,ai⟩ := name_number s w ax
    obtain ⟨j,uj⟩ := name_number s w (a:=u)
      (s.trees.height.1 _ ax _ ((J.initial.mem _ _).mpr ua))
    exact ⟨i,j,ai,uj,(read _ _).mpr ⟨_,_,(w.names _ _).mp ai,(w.names _ _).mp uj,e⟩⟩

theorem branch_abs (ax : M.mem ((inclusion p).i a) s.P.a)
    (map : IU4103.maps ((inclusion p).i u) M.omega M.omega) (n v : N (inner p)) :
    Branch W a u n v ↔
      asN M (IU4101LimitLocation.address s.L s.W ((inclusion p).i a)
        ((inclusion p).i u) ((inclusion p).number n)) = (inclusion p).number v := by
  let J := inclusion p
  let t := tab (S n) (IU823FO.val (inner p) u)
  have tabEq : J.number t = tab (S (J.number n)) (IU823FO.val M (J.i u)) := by
    have h := J.tab_abs (g:=IU823FO.val M (J.i u)) (fnVal (inner p) u) (J.number_read u) (S n)
    rw [J.number_succ] at h
    exact h
  have test (i : N (inner p)) (ai : Names W.E W.G a i) :
      (inner p).mem (cp (S 0) (cp i (cp n (cp t v)))).v W.q.v ↔
        asN M (IU4101LimitLocation.address s.L s.W (J.i a) (J.i u) (J.number n)) = J.number v := by
    refine (J.initial.mem _ _).symm.trans ?_
    change M.mem (J.number _).v (J.real W.q).v ↔ _
    rw [J.cp_abs,J.number_succ,J.number_zero,J.cp_abs,J.cp_abs,J.cp_abs,tabEq]
    exact (w.bits.2 _ _ _ _).trans (branch_bit_reads s ((w.names _ _).mp ai) map _ _)
  obtain ⟨i,ai⟩ := name_number s w ax
  exact ⟨fun ⟨j,aj,h⟩ => (test j aj).mp h,fun h => ⟨i,ai,(test i ai).mpr h⟩⟩

theorem rung_abs (n : N (inner p)) :
    (inclusion p).i (IU4101LimitLocation.rung W.L a n) =
      IU4101LimitLocation.rung s.L ((inclusion p).i a) ((inclusion p).number n) := by
  unfold IU4101LimitLocation.rung
  rw [(inclusion p).object_read,(inclusion p).object_read,w.ladder]
  rfl

end IU4101Chart
