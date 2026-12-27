import IU4101ChartThreshold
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



theorem prefix_number {u : M.obj} (map : IU4103.maps u M.omega M.omega) (n : N M) :
    IU4101LimitLocation.word u n = literalPrefix (IU823FO.val M u) (S n) := by
  apply M.ext
  intro z
  refine (word_past u n z).trans (Iff.trans ?_ (literalPrefix_spec (fnVal M u) (S n) z).symm)
  have e (i : N M) : (IU823FO.val M u i).v = IU823FO.read M u i.v := by
    have t := (numeric_read map i.ok).1
    exact congrArg N.v (asN_v (⟨_,t⟩ : N M))
  constructor
  · rintro ⟨h,i,il,y,pr⟩
    let a : N M := ⟨i,IU633FO.below il⟩
    refine ⟨a,il,?_⟩
    rw [e]
    exact ((pair_iff _ _ _).mp pr).trans (congrArg (M.ordered i)
      ((numeric_read map a.ok).2 y |>.mp ((val_iff _ _ _).mp ⟨z,h,pr⟩)))
  · rintro ⟨i,lt,rfl⟩
    rw [e]
    exact ⟨(numeric_read map i.ok).2 _ |>.mpr rfl,i.v,lt,_,(pair_iff _ _ _).mpr rfl⟩

def ParentBit (i k j n : N M) :=
  ∃ a b, RankKey s a i ∧ RankKey s b j ∧ ParentCoord (IU823FO.read M s.T a) k.v b n.v

def BranchBit (i n t v : N M) :=
  ∃ a u, RankKey s a i ∧ tab (S n) (IU823FO.val M u) = t ∧
    asN M (IU823FO.read M (wordBank s.W (IU4101LimitLocation.rung s.L a n))
      (literalPrefix (IU823FO.val M u) (S n))) = v

theorem parent_bit_d {i k j n : Γ → N M} (di : Num A i) (dk : Num A k) (dj : Num A j)
    (dn : Num A n) : D A (fun t => ParentBit s (i t) (k t) (j t) (n t)) := by
  apply D.ex
  apply D.ex
  let a := (V.last A).up
  let b := V.last A.up
  refine (rank_num s a di.up.up).and ((rank_num s b dj.up.up).and ?_)
  have h := val_d ((V.const s.T).rd a) dk.v.up.up (b.ord dn.v.up.up)
  exact h.congr fun _ => ⟨fun e => ⟨_,e,(pair_iff _ _ _).mpr rfl⟩,fun ⟨z,e,pr⟩ =>
    (pair_iff _ _ _).mp pr ▸ e⟩

theorem branch_bit_d {i n t v : Γ → N M} (di : Num A i) (dn : Num A n) (dt : Num A t)
    (dv : Num A v) : D A (fun x => BranchBit s (i x) (n x) (t x) (v x)) := by
  apply D.ex
  apply D.ex
  let a := (V.last A).up
  let u := V.last A.up
  let r := ((V.const s.L).rd a).rd dn.v.up.up
  let w := IU4101ADBridge.literalPrefix_code (FnV.rd u) dn.up.up.s
  exact (rank_num s a di.up.up).and (((dn.up.up.s.tab (FnV.rd u)).eq dt.up.up).and
    ((Num.norm ((word_bank_code s.W r).rd w)).eq dv.up.up))

theorem branch_bit_reads {a u : M.obj} (key : RankKey s a k)
    (map : IU4103.maps u M.omega M.omega) (n v : N M) :
    BranchBit s k n (tab (S n) (IU823FO.val M u)) v ↔
      asN M (IU4101LimitLocation.address s.L s.W a u n) = v := by
  unfold IU4101LimitLocation.address
  rw [prefix_number map n]
  constructor
  · rintro ⟨b,p,h,t,e⟩
    have ba := key_obj s h key
    subst b
    unfold literalPrefix at e ⊢
    rwa [t] at e
  exact fun e => ⟨a,u,key,rfl,e⟩

end IU4101Chart
