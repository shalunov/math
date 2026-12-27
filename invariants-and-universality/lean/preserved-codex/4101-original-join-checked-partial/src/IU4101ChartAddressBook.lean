import IU4101ChartHardware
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



def Wiring (q : Real M) :=
  (∀ i k j n : N M, M.mem (cp 0 (cp i (cp k (cp j n)))).v q.v ↔ ParentBit s i k j n) ∧
  (∀ i n t v : N M, M.mem (cp (S 0) (cp i (cp n (cp t v)))).v q.v ↔ BranchBit s i n t v)

theorem write_wiring : ∃ q, Wiring s q := by
  let R (w : N M) :=
    (lo w = 0 ∧ ParentBit s (lo (hi w)) (lo (hi (hi w))) (lo (hi (hi (hi w)))) (hi (hi (hi (hi w))))) ∨
    (lo w = S 0 ∧ BranchBit s (lo (hi w)) (lo (hi (hi w))) (lo (hi (hi (hi w)))) (hi (hi (hi (hi w)))))
  have d : D (base M) (fun x => R (asN M x)) := by
    let w := Num.norm (V.root M)
    exact ((w.lo.eq (Num.const _)).and
      (parent_bit_d s w.hi.lo w.hi.hi.lo w.hi.hi.hi.lo w.hi.hi.hi.hi)).or
      ((w.lo.eq (Num.const _)).and
        (branch_bit_d s w.hi.lo w.hi.hi.lo w.hi.hi.hi.lo w.hi.hi.hi.hi))
  obtain ⟨q,h⟩ := make_real R d
  refine ⟨q,?_,?_⟩
  all_goals
    intros
    rw [h]
    simp [R,lo_cp,hi_cp,sn,(sn (0 : N M)).symm]

structure WiringData (K : Model.{u}) where
  E : K.obj
  G : K.obj
  q : Real K
  L : K.obj

def Ancestry (W : WiringData M) (a : M.obj) (k : N M) (b : M.obj) (n : N M) :=
  ∃ i j : N M, Names W.E W.G a i ∧ Names W.E W.G b j ∧ M.mem (cp 0 (cp i (cp k (cp j n)))).v W.q.v

def Branch (W : WiringData M) (a u : M.obj) (n v : N M) :=
  ∃ i : N M, Names W.E W.G a i ∧
    M.mem (cp (S 0) (cp i (cp n (cp (tab (S n) (IU823FO.val M u)) v)))).v W.q.v

theorem ancestry_d (W : WiringData M) {a b : Γ → M.obj} {k n : Γ → N M}
    (da : V A a) (dk : Num A k) (db : V A b) (dn : Num A n) :
    D A (fun t => Ancestry W (a t) (k t) (b t) (n t)) := by
  apply D.exN
  apply D.exN
  let i := Num.norm (V.last A).up
  let j := Num.norm (V.last A.up)
  exact (names_d _ _ da.up.up i).and ((names_d _ _ db.up.up j).and
    (((Num.const _).cp (i.cp (dk.up.up.cp (j.cp dn.up.up)))).v.mem (V.const _)))

theorem branch_d (W : WiringData M) {a u : Γ → M.obj} {n v : Γ → N M}
    (da : V A a) (du : V A u) (dn : Num A n) (dv : Num A v) :
    D A (fun t => Branch W (a t) (u t) (n t) (v t)) := by
  apply D.exN
  let i := Num.norm (V.last A)
  let w := dn.s.tab (FnV.rd du)
  exact (names_d _ _ da.up i).and
    (((Num.const _).cp (i.cp (dn.up.cp (w.up.cp dv.up)))).v.mem (V.const _))

structure Wired (p : Real M) (W : WiringData (inner p)) : Prop where
  names : NamesExact s p W.E W.G
  bits : Wiring s ((inclusion p).real W.q)
  ladder : (inclusion p).i W.L = s.L

end IU4101Chart
