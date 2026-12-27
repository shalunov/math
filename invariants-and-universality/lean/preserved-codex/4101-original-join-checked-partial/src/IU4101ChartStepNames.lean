import IU4101ChartOldPairs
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



def SlotName (E G x : M.obj) (k : N M) :=
  (∃ i : N M, i.v = x ∧ cp 0 i = k) ∨
    ∃ i : N M, Names E G x i ∧ cp (S 0) i = k

def StepName (E G : M.obj) (r : Real M) (x z y : M.obj) :=
  ∃ i k j : N M, Names E G x i ∧ SlotName E G z k ∧ Names E G y j ∧
    M.mem (cp (S 0) (cp i (cp k j))).v r.v

theorem slot_name_d (E G : M.obj) {x : Γ → M.obj} {n : Γ → N M} (u : V A x) (v : Num A n) :
    D A (fun t => SlotName E G (x t) (n t)) := by
  let i := Num.norm (V.last A)
  apply D.or
  · apply D.exN
    exact (i.v.eq u.up).and (((Num.const _).cp i).eq v.up)
  · apply D.exN
    exact (names_d E G u.up i).and (((Num.const _).cp i).eq v.up)

theorem step_name_d (E G : M.obj) (r : Real M) {x z y : Γ → M.obj}
    (u : V A x) (v : V A z) (w : V A y) :
    D A (fun t => StepName E G r (x t) (z t) (y t)) := by
  apply D.exN
  apply D.exN
  apply D.exN
  let i := Num.norm (V.last A).up.up
  let k := Num.norm (V.last A.up).up
  let j := Num.norm (V.last A.up.up)
  exact (names_d E G u.up.up.up i).and ((slot_name_d E G v.up.up.up k).and
    ((names_d E G w.up.up.up j).and
      (((Num.const _).cp (i.cp (k.cp j))).v.mem (V.const r.v))))

theorem ladder_types {x z y : M.obj} (h : IU4102.rel s.L x z y) :
    IU4102.le x s.P.a ∧ (M.mem z M.omega ∨ M.mem z s.P.a) ∧ M.mem y s.P.a := by
  obtain ⟨l,xl,zy⟩ := h
  have xa := (IU4103.typed s.trees.ladders.1 xl).1.1
  have sub := IU4103.subOfLe s.trees.height xa
  rcases s.trees.ladders.2 _ _ xl with ⟨g,_⟩|⟨g,_⟩
  · obtain ⟨zx,yx⟩ := IU4103.typed g zy
    exact ⟨xa,.inr (sub _ zx),sub _ yx⟩
  · obtain ⟨zw,yx⟩ := IU4103.typed g zy
    exact ⟨xa,.inl zw,sub _ yx⟩

variable (p : Real M) {E G : (inner p).obj}
theorem step_name_exact {q : Real M} {r : Real (inner p)}
    (tracks : Tracks s q) (image : (inclusion p).real r = q) (correct : NamesExact s p E G)
    (x z y : (inner p).obj) :
    IU4102.rel s.L ((inclusion p).i x) ((inclusion p).i z) ((inclusion p).i y) ↔
      StepName E G r x z y := by
  let J := inclusion p
  have bit (i k j : N (inner p)) :
      (inner p).mem (cp (S 0) (cp i (cp k j))).v r.v ↔
      LadderBit s (J.number i) (J.number k) (J.number j) := by
    have eq : J.i r.v = q.v := congrArg Real.v image
    have key : J.number (cp (S 0) (cp i (cp k j))) =
        cp (S 0) (cp (J.number i) (cp (J.number k) (J.number j))) := by
      rw [J.cp_abs,J.number_succ,J.number_zero,J.cp_abs,J.cp_abs]
    refine (J.initial.mem _ _).symm.trans ?_
    rw [eq,← show (J.number (cp (S 0) (cp i (cp k j)))).v =
      J.i (cp (S 0) (cp i (cp k j))).v from rfl,key]
    exact tracks.2 _ _ _
  constructor
  · intro e
    obtain ⟨xa,za,ya⟩ := ladder_types s e
    obtain ⟨i,xi⟩ := key_at s xa
    obtain ⟨j,yj⟩ := key_at s (.inl ya)
    obtain ⟨m,rfl⟩ := J.number_surj i
    obtain ⟨n,rfl⟩ := J.number_surj j
    have slot : ∃ k, SlotName E G z k ∧ SlotKey s (J.i z) (J.number k) := by
      rcases za with zw|za
      · let l : N (inner p) := ⟨z,(J.initial.mem _ _).mp (J.omega.symm ▸ zw)⟩
        exact ⟨cp 0 l,.inl ⟨l,rfl,rfl⟩,.inl ⟨J.number l,rfl,by rw [J.cp_abs,J.number_zero]⟩⟩
      · obtain ⟨l,zl⟩ := key_at s (.inl za)
        obtain ⟨u,rfl⟩ := J.number_surj l
        exact ⟨cp (S 0) u,.inr ⟨u,(correct _ _).mpr zl,rfl⟩,
          .inr ⟨_,zl,by rw [J.cp_abs,J.number_succ,J.number_zero]⟩⟩
    obtain ⟨k,a,b⟩ := slot
    exact ⟨m,k,n,(correct _ _).mpr xi,a,(correct _ _).mpr yj,
      (bit m k n).mpr ⟨_,_,_,xi,b,yj,e⟩⟩
  · rintro ⟨i,k,j,xi,zk,yj,b⟩
    obtain ⟨a,c,d,ai,ck,dj,h⟩ := (bit i k j).mp b
    have slot : SlotKey s (J.i z) (J.number k) := by
      rcases zk with ⟨l,hz,rfl⟩|⟨l,lz,rfl⟩
      · exact .inl ⟨J.number l,congrArg J.i hz,by rw [J.cp_abs,J.number_zero]⟩
      · exact .inr ⟨_,(correct _ _).mp lz,by rw [J.cp_abs,J.number_succ,J.number_zero]⟩
    rw [key_obj s ai ((correct _ _).mp xi),slot_obj s ck slot,key_obj s dj ((correct _ _).mp yj)] at h
    exact h

end IU4101Chart
