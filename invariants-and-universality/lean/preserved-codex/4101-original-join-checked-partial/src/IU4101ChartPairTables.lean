import IU4101ChartAddressRead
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



def Link (R i : M.obj) (k l : N M) := M.mem (cp k l).v (IU823FO.read M R i)

def Twin (U V : N M → Prop) (R : N M → N M → Prop) :=
  (∀ i, U i → ∃ j, V j ∧ R i j) ∧ ∀ j, V j → ∃ i, U i ∧ R i j

theorem twin_d {U W : Γ → N M → Prop} {R i : Γ → M.obj}
    (u : D A.up (fun t => U t.1 (asN M t.2)))
    (w : D A.up (fun t => W t.1 (asN M t.2)))
    (dR : V A R) (di : V A i) : D A (fun a => Twin (U a) (W a) (Link (R a) (i a))) := by
  have rev {X : Γ → N M → Prop} (d : D A.up (fun t => X t.1 (asN M t.2))) :
      D A.up.up (fun t => X t.1.1 (asN M t.2)) := by
    apply D.pull (B:=A.up.up) (r:=fun t => (t.1.1,t.2)) d
    intro f hf
    rcases hf with rfl|⟨x,hx,rfl⟩
    · exact .inl rfl
    exact .inr ⟨_,.inr ⟨_,hx,rfl⟩,rfl⟩
  let x := Num.norm (V.last A).up
  let y := Num.norm (V.last A.up)
  let z := (dR.rd di).up.up
  apply D.and
  · apply D.allN
    apply u.imp
    apply D.exN
    exact (rev w).and ((x.cp y).v.mem z)
  · apply D.allN
    apply w.imp
    apply D.exN
    exact (rev u).and ((y.cp x).v.mem z)

def NextRule (W : WiringData M) (R a i x y : M.obj) (k l : N M) :=
  Twin (fun n : N M => M.mem n.v (rawPath a x k)) (fun n : N M => M.mem n.v (rawPath a y l))
    (Link R i) ∧
  ∀ b, M.mem b a → Twin (Ancestry W a k b) (Ancestry W a l b) (Link R b)

def LimitRule (W : WiringData M) (R a x y : M.obj) (k l : N M) :=
  ∀ n : N M, ∃ i j, Branch W a (rawPath a x k) n i ∧ Branch W a (rawPath a y l) n j ∧
    Link R (IU4101LimitLocation.rung W.L a n) i j

def PairRule (W : WiringData M) (R a x y : M.obj) (k l : N M) :=
  (IU4102.void a → rawPath a x k = rawPath a y l) ∧
    (∀ i, IU4102.succ i a → NextRule W R a i x y k l) ∧
    (IU4102.lim a → LimitRule W R a x y k l)

theorem path_d {a x : Γ → M.obj} {k : Γ → N M}
    (da : V A a) (dx : V A x) (dk : Num A k) :
    V A (fun t => rawPath (a t) (x t) (k t)) := (dx.rd da).rd dk.v

theorem next_d (W : WiringData M) {R a i x y : Γ → M.obj} {k l : Γ → N M}
    (dR : V A R) (da : V A a) (di : V A i) (dx : V A x) (dy : V A y) (dk : Num A k) (dl : Num A l) :
    D A (fun t => NextRule W (R t) (a t) (i t) (x t) (y t) (k t) (l t)) := by
  apply D.and
  · let n := Num.norm (V.last A)
    apply twin_d _ _ dR di
    · exact n.v.mem (path_d da dx dk).up
    exact n.v.mem (path_d da dy dl).up
  · apply D.all
    apply ((V.last A).mem da.up).imp
    apply twin_d _ _ dR.up (V.last A)
    · exact ancestry_d _ da.up.up dk.up.up (V.last A).up (Num.norm (V.last A.up))
    exact ancestry_d _ da.up.up dl.up.up (V.last A).up (Num.norm (V.last A.up))

end IU4101Chart
