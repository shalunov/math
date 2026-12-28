import IU4102DualTrials

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101FiniteBasis IU4101SignedBasis IU4101SingleMatching
open IU4101OrdinalAlphabet IU4101PhysicalEdgeRows IU4101MatchingCertificate
open IU4101SingleTreeDock IU4101TemporaryTreeCompletion IU4101FiniteTreeExtension IU4101ClosedShapeCode
open IU4101NumericBorel IU4101CoreRequestSequence IU4101SignedDemandRoster IU4101SortedDemandClosure IU4101Fusion IU4101Lock IU4102.Native Classical
noncomputable section
namespace IU4102Physical
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 18000000
set_option maxRecDepth 14000
variable {I z o e N₀ X Y Z U V₀ V₁ D₀ D₁ x y z₀ k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ : M.obj}
variable {w v t d r n l m : N M}
open IU4101LimitActualPath IU4101FrozenAncestors IU4101ClosedPathFreeze IU4101ContinuationDenseLean
open IU4101PhysicalFreeze IU4101TwoSortStage IU4101LimitLocation
open IU4102PreparedSplit IU4101CanonicalRawPoint IU4101Chart IU4101LookupPoolAlignment
open IU4101RecordKeyFilter IU4101PhysicalLookupJoin IU4101RankLabelledDemands IU4101LookupBank
open IU4101PhysicalPacketRoster IU4101RenderedRestrictionWords IU4101PhysicalRecordRestriction
open IU4101NumericBorel IU4101FirstSuccessorRestriction IU4101MixedPhysicalPlacement
variable {s : Setting M} {R T A₀ A₁ U₀ U₁ Y₀ Y₁ d₀ d₁ H : M.obj}
variable {n₀ n₁ w₀ w₁ a b l₀ l₁ : N M}
open IU4101DepthSort IU4101SelectedTail IU4101OrderedNumericWords IU4101FiniteRenderBorel
open IU4101DualSuccessorPlacement IU4101LookupSeparation IU4101MarkerOwnership
variable (s : Setting M) {label U' V' : N M}

def requestBit (Y i : M.obj) (b l : N M) : N M :=
  if RawTest Y i (hi b).v l.v (0 : N M).v then 1 else 0

theorem requestBit_eq (Y i : M.obj) (b l : N M) :
    requestBit Y i b l = 1 ↔ RawTest Y i (hi b).v l.v (0 : N M).v := by
  unfold requestBit
  split
  · exact iff_of_true rfl (by assumption)
  exact iff_of_false (Ne.symm nz) (by assumption)

theorem requestBitCode (Y i : M.obj) (l : N M) {b : Γ → N M} (db : Num A b) :
    Num A (fun t => requestBit Y i (b t) l) :=
  Num.cond (raw_test_code (V.const Y) (V.const i) db.hi.v (V.const l.v)
    (V.const (0 : N M).v)) (Num.const 1) (Num.const 0)

def ask (d i Y : M.obj) (l V label a b : N M) :=
  cp 1 (cp (cp label (trial s d i (hi a) V)) (requestBit Y i b l))

theorem actualAsk (d i Y : M.obj) (l V label a b m r : N M) :
    actualEdge m r (rankIndex s.P i) (ask s d i Y l V label a b) =
      edgeWord (rankIndex s.P i) (cp m label) (trial s d i (hi a) V) := by
  simp only [actualEdge,ask,IU4101RankLabelledDemands.side,observed,lo_cp,hi_cp,ite_eq_right nz]

theorem askBit (d i Y : M.obj) (l V label a b : N M) :
    expected (ask s d i Y l V label a b) = requestBit Y i b l := by
  simp only [expected,ask,hi_cp,requestBit]
  split <;> simp

theorem upperRows (d i Y : M.obj) (l WV label w : N M) :
    ∃ u, ∀ z, Member u z ↔
      ∃ a b, Meets w a b ∧ rank s.P.I (lo a) = i ∧ z = ask s d i Y l WV label a b := by
  let p (j : N M) := rank s.P.I (lo (lo (look w j))) = i
  have dp : TestCode p := fun j =>
    (rank_code (V.const s.P.I) ((Num.const w).look j).lo.lo).eq (V.const i)
  let t := positions p (lo w)
  let f := fun j => look w (look t j)
  let u := fun j => ask s d i Y l WV label (lo (f j)) (hi (f j))
  have code : Inside u := by
    let a := (Num.const w).look ((Num.const t).look (Num.norm (V.root M)))
    exact graph_exists ((Num.const 1).cp (((Num.const label).cp
      (trial_code s d i a.lo.hi (Num.const WV))).cp (requestBitCode Y i l a.hi)))
  refine ⟨tab (lo t) u,?_⟩
  intro z
  constructor
  · rintro ⟨j,hj,rfl⟩
    rw [lo_tab] at hj
    obtain ⟨lt,eq⟩ := (member_positions dp (lo w) _).mp ⟨j,hj,rfl⟩
    refine ⟨lo (f j),hi (f j),⟨_,lt,(IU4101DenseMixed.pair_split _).symm⟩,eq,?_⟩
    exact look_tab code hj
  rintro ⟨a,b,⟨k,hk,read⟩,eq,rfl⟩
  obtain ⟨j,hj,e⟩ := (member_positions dp (lo w) k).mpr
    ⟨hk,by simp only [p,read,lo_cp,eq]⟩
  refine ⟨j,by rw [lo_tab]; exact hj,?_⟩
  rw [look_tab code hj]
  simp only [u,f,t,e,read,lo_cp,hi_cp]

end IU4102Physical
