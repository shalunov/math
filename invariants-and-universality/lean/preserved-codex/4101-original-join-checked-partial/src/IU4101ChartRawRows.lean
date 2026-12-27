import IU4101ChartFixedTarget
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



theorem val_d {f x y : Γ → M.obj} (df : V A f) (dx : V A x) (dy : V A y) :
    D A (fun t => IU4102.val (f t) (x t) (y t)) :=
  ((dx.ord dy).mem df).congr (fun _ => (val_iff _ _ _).symm)

theorem row_d {f x y : Γ → M.obj} (df : V A f) (dx : V A x) (dy : V A y) :
    D A (fun t => IU4102.row (f t) (x t) (y t)) := by
  apply D.ex
  exact (val_d df.up dx.up (V.last A)).and (dy.up.mem (V.last A))

theorem test_d {x i : Γ → M.obj} {k n m : Γ → N M}
    (dx : V A x) (di : V A i) (dk : Num A k) (dn : Num A n) (dm : Num A m) :
    D A (fun t => RawTest (x t) (i t) (k t).v (n t).v (m t).v) := by
  have z : D A (fun t => IU4102.void (i t)) := by
    apply D.all
    exact ((V.last A).mem di.up).neg
  have sc : D A (fun t => ∃ j, IU4102.succ j (i t)) := by
    apply D.ex
    exact succ_code (V.last A) di.up
  apply D.ex
  apply D.ex
  let f := (V.last A).up
  let a := V.last A.up
  exact (val_d dx.up.up di.up.up f).and ((val_d f dk.v.up.up a).and
    (((z.or (z.neg.and sc.neg)).up.up.and (val_d a dn.v.up.up dm.v.up.up)).or
      (sc.up.up.and (dn.v.up.up.mem a))))

def Wide (u : N M) := ∀ x, M.mem x s.P.X → IU4102.row s.P.O u.v x
def Probe (u i k n m : N M) := ∃ r, RankKey s r i ∧
  ∀ x, M.mem x s.P.X → (IU4102.row s.P.O u.v x ↔ RawTest x r k.v n.v m.v)

theorem wide_d {u : Γ → N M} (du : Num A u) : D A (fun t => Wide s (u t)) := by
  apply D.all
  exact ((V.last A).mem (V.const _)).imp (row_d (V.const _) du.v.up (V.last A))

theorem probe_d {u i k n m : Γ → N M}
    (du : Num A u) (di : Num A i) (dk : Num A k) (dn : Num A n) (dm : Num A m) :
    D A (fun t => Probe s (u t) (i t) (k t) (n t) (m t)) := by
  apply D.ex
  refine (rank_num s (V.last A) di.up).and ?_
  apply D.all
  let x := V.last A.up
  exact (x.mem (V.const _)).imp ((row_d (V.const _) du.v.up.up x).iff
    (test_d x (V.last A).up dk.up.up dn.up.up dm.up.up))

theorem read_probe {u : N M} (hx : M.mem x s.P.X) (h : IU4102.row s.P.O u.v x) :
    Wide s u ∨ ∃ i k n m r, Probe s u i k n m ∧ RankKey s r i ∧
      M.mem r s.P.a ∧ RawTest x r k.v n.v m.v := by
  by_cases c : ∃ r k n m, readCoord s.P u.v r k n m
  · obtain ⟨r,k,n,m,e⟩ := c
    have q := oldRow_test s.P (j:=u) e
    obtain ⟨f,a,xf,fa,obs⟩ := ((q x).mp h).2
    have raw := (s.P.raw _).mp hx
    have ra := (IU4103.typed raw.family xf).1
    obtain ⟨i,ri⟩ := key_at s (.inl ra)
    have go (kw : M.mem k M.omega) (nw : M.mem n M.omega) (mw : M.mem m M.omega) :
        ∃ k' n' m' : N M, Probe s u i k' n' m' ∧ RawTest x r k'.v n'.v m'.v :=
      ⟨⟨k,kw⟩,⟨n,nw⟩,⟨m,mw⟩,⟨r,ri,fun y hy => (q y).trans (and_iff_right hy)⟩,((q x).mp h).2⟩
    right
    refine ⟨i,?_⟩
    suffices ∃ k' n' m' : N M, Probe s u i k' n' m' ∧ RawTest x r k'.v n'.v m'.v by
      obtain ⟨k',n',m',p,t⟩ := this
      exact ⟨k',n',m',r,p,ri,ra,t⟩
    rcases obs with ⟨z|l,t⟩|⟨⟨j,sc⟩,t⟩
    · obtain ⟨kw,w⟩ := IU4103.typed (raw.base _ _ xf z) fa
      obtain ⟨nw,b⟩ := IU4103.typed w t
      exact go kw nw (bitsInsideOmega s.P.H s.P.hw b)
    · obtain ⟨kw,w⟩ := IU4103.typed (raw.limit _ _ xf l) fa
      obtain ⟨nw,mw⟩ := IU4103.typed w t
      exact go kw nw mw
    · obtain ⟨kw,b⟩ := IU4103.typed (raw.successor _ _ _ xf sc) fa
      have erase {y m₁ m₂ : M.obj} : RawTest y r k n m₁ → RawTest y r k n m₂ := by
        rintro ⟨b,d,p,v,⟨z|l,_⟩|a⟩
        · exact (z j ((sc j).mpr (.inr rfl))).elim
        · exact (l.2 ⟨j,sc⟩).elim
        exact ⟨b,d,p,v,.inr a⟩
      exact ⟨⟨k,kw⟩,⟨n,b n t⟩,0,⟨r,ri,fun y hy =>
        (q y).trans ((and_iff_right hy).trans ⟨erase,erase⟩)⟩,erase ((q x).mp h).2⟩
  exact .inl (fun y hy => (oldRow_blank s.P u c y).mpr hy)

end IU4101Chart
