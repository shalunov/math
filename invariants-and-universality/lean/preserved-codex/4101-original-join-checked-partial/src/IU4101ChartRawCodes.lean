import IU4101ChartRawBits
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



def ReadSource (E G : M.obj) (r : Real M) (j : N M) (x : M.obj) :=
  M.mem (cp 0 j).v r.v ∨
  ∃ (y : M.obj) (i k n m : N M), Names E G y i ∧
    M.mem (cp (S 0) (cp j (cp i (cp k (cp n m))))).v r.v ∧ RawTest x y k.v n.v m.v

theorem source_d (E G : M.obj) (r : Real M) {j : Γ → N M} {x : Γ → M.obj}
    (dj : Num A j) (dx : V A x) : D A (fun t => ReadSource E G r (j t) (x t)) := by
  refine (((Num.const _).cp dj).v.mem (V.const _)).or ?_
  apply D.ex
  apply D.exN
  apply D.exN
  apply D.exN
  apply D.exN
  let y := (V.last A).up.up.up.up
  let i := Num.norm (V.last A.up).up.up.up
  let k := Num.norm (V.last A.up.up).up.up
  let n := Num.norm (V.last A.up.up.up).up
  let m := Num.norm (V.last A.up.up.up.up)
  let code := (Num.const (S (0 : N M))).cp (dj.up.up.up.up.up.cp (i.cp (k.cp (n.cp m))))
  exact (names_d _ _ y i).and ((code.v.mem (V.const _)).and
    (test_d dx.up.up.up.up.up y k n m))

variable (p : Real M) {α E G : (inner p).obj}

theorem read_source {q : Real M} {r : Real (inner p)}
    (bits : SourceBits s q) (e : (inclusion p).real r = q)
    (ea : (inclusion p).i α = s.P.a) (correct : NamesExact s p E G)
    (x : (inner p).obj) (hx : M.mem ((inclusion p).i x) s.P.X) (j : N (inner p)) :
    IU4102.row s.P.O ((inclusion p).number j).v ((inclusion p).i x) ↔ ReadSource E G r j x := by
  let J := inclusion p
  have bit (t : N (inner p)) :
      (inner p).mem t.v r.v ↔ M.mem (J.number t).v q.v := by
    have image : J.i r.v = q.v := congrArg Real.v e
    rw [← image]
    exact (J.initial.mem _ _).symm
  have all : (inner p).mem (cp 0 j).v r.v ↔ Wide s (J.number j) := by
    rw [bit,J.cp_abs,J.number_zero]
    exact bits.1 _
  have test (i k n m : N (inner p)) :
      (inner p).mem (cp (S 0) (cp j (cp i (cp k (cp n m))))).v r.v ↔
        Probe s (J.number j) (J.number i) (J.number k) (J.number n) (J.number m) := by
    rw [bit,J.cp_abs,J.number_succ,J.number_zero,J.cp_abs,J.cp_abs,J.cp_abs,J.cp_abs]
    exact bits.2 _ _ _ _ _
  constructor
  · intro h
    rcases read_probe s hx h with a|⟨i,k,n,m,y,q,yi,ya,t⟩
    · exact .inl (all.mpr a)
    obtain ⟨u,_,rfl⟩ := (J.initial.down α y).mp (ea.symm ▸ ya)
    obtain ⟨i',rfl⟩ := J.number_surj i
    obtain ⟨k',rfl⟩ := J.number_surj k
    obtain ⟨n',rfl⟩ := J.number_surj n
    obtain ⟨m',rfl⟩ := J.number_surj m
    exact .inr ⟨u,i',k',n',m',(correct _ _).mpr yi,(test _ _ _ _).mpr q,
      (IU4101RawInitial.raw_test_abs J _ _ _ _ _).mp t⟩
  · rintro (h|⟨u,i,k,n,m,ui,h,t⟩)
    · exact all.mp h _ hx
    obtain ⟨z,zi,hz⟩ := (test _ _ _ _).mp h
    have zu := key_obj s zi ((correct _ _).mp ui)
    rw [zu] at hz
    exact (hz _ hx).mpr ((IU4101RawInitial.raw_test_abs J _ _ _ _ _).mpr t)

end IU4101Chart
