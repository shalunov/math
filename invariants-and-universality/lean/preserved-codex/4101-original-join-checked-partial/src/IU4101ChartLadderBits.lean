import IU4101ChartRankNames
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



def SlotKey (x : M.obj) (n : N M) :=
  (∃ i : N M, i.v = x ∧ cp 0 i = n) ∨
  ∃ i : N M, RankKey s x i ∧ cp (S 0) i = n

theorem slot_d {x : Γ → M.obj} {n : Γ → N M} (u : V A x) (v : Num A n) :
    D A (fun t => SlotKey s (x t) (n t)) := by
  let i := Num.norm (V.last A)
  apply D.or
  · apply D.exN
    exact (i.v.eq u.up).and (((Num.const _).cp i).eq v.up)
  · apply D.exN
    exact (rank_num s u.up i).and (((Num.const _).cp i).eq v.up)

theorem slot_obj (e : SlotKey s x k) (f : SlotKey s y k) : x = y := by
  rcases e with ⟨i,g,rfl⟩|⟨i,g,rfl⟩ <;> rcases f with ⟨j,h,u⟩|⟨j,h,u⟩
  · exact g.symm.trans ((congrArg N.v (cp_inj u).2.symm).trans h)
  · exact (sn _ (cp_inj u).1).elim
  · exact (sn _ (cp_inj u).1.symm).elim
  · exact key_obj s g ((cp_inj u).2 ▸ h)

def LadderBit (i k j : N M) :=
  ∃ x z y : M.obj, RankKey s x i ∧ SlotKey s z k ∧ RankKey s y j ∧ IU4102.rel s.L x z y

theorem ladder_bit_d {i k j : Γ → N M} (u : Num A i) (v : Num A k) (w : Num A j) :
    D A (fun t => LadderBit s (i t) (k t) (j t)) := by
  apply D.ex
  apply D.ex
  apply D.ex
  let x := (V.last A).up.up
  let z := (V.last A.up).up
  let y := V.last A.up.up
  refine (rank_num s x u.up.up.up).and
    ((slot_d s z v.up.up.up).and ((rank_num s y w.up.up.up).and ?_))
  have rd : D A.up.up.up (fun t => ∃ l, M.atPair s.L t.1.1.2 l ∧ M.atPair l t.1.2 t.2) := by
    apply D.ex
    let l := V.last A.up.up.up
    exact ((x.up.ord l).mem (V.const s.L)).and ((z.up.ord y.up).mem l)
  exact rd.congr (by intro t; simp only [IU4102.rel,val_iff])

def Tracks (q : Real M) :=
  (∀ i j : N M, M.mem (cp 0 (cp i j)).v q.v ↔ Jump s i j) ∧
  (∀ i k j : N M, M.mem (cp (S 0) (cp i (cp k j))).v q.v ↔ LadderBit s i k j)

theorem write_tracks : ∃ q, Tracks s q := by
  let R (n : N M) :=
    (lo n = 0 ∧ Jump s (lo (hi n)) (hi (hi n))) ∨
    (lo n = S 0 ∧ LadderBit s (lo (hi n)) (lo (hi (hi n))) (hi (hi (hi n))))
  have d : D (base M) (fun x => R (asN M x)) := by
    let n := Num.norm (V.root M)
    exact ((n.lo.eq (Num.const _)).and (d_jump s n.hi.lo n.hi.hi)).or
      ((n.lo.eq (Num.const _)).and (ladder_bit_d s n.hi.lo n.hi.hi.lo n.hi.hi.hi))
  obtain ⟨P,hP⟩ := sep M.omega d
  let q : Real M := ⟨P,fun x hx => ((hP x).mp hx).1⟩
  have bits (n : N M) : M.mem n.v q.v ↔ R n :=
    (hP n.v).trans (by rw [asN_v]; exact and_iff_right n.ok)
  refine ⟨q,?_,?_⟩
  all_goals
    intros
    rw [bits]
    simp [R,lo_cp,hi_cp,sn,(sn (0 : N M)).symm]

end IU4101Chart
