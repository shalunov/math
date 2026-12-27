import IU4101LockAtom

open IU4101TemporaryCoreGuard IU4101MarkerSpine
open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101OrdinalAlphabet IU4101PhysicalEdgeRows IU4101LimitActualPath
open IU4101ConeSupport IU4101LimitLocation IU4101FrozenAncestors IU4101PhysicalFreeze IU4101TypedGuardTests
open IU4101TwoSortStage IU4101NumericBorel IU4101OrderedNumericWords IU4101DepthSort
open IU4101DemandCoordinates IU4101SortedDemandClosure IU4101ContinuationDenseLean
open IU4101SignedDemandRoster IU4101CoreRequestSequence IU4101SingleMatching
open IU4101SingleTreeDock IU4101TemporaryTreeCompletion IU4101MatchingCertificate
open IU4101FreezeRoster IU4101ClosedPathFreeze IU4101FiniteTreeExtension IU4101FiniteBasis
open IU4101ClosedShapeCode IU4101SignedBasis IU4101Fusion IU4102.Native Classical
noncomputable section
namespace IU4101Lock
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 50000000
set_option maxRecDepth 17500

variable {P : RawPlan M} {L W U x y : M.obj} {w p q : N M}

variable {C R : M.obj}

theorem all_inspected (trees : AddressTrees M.omega P.a L W)
    (act : TreeAction M.omega P.a L W U)
    (sh : ClosedShape P L W w) (com : Completes P.a P.I U w)
    (hx : M.mem x P.X) (hy : M.mem y P.X) (move : MovedDiagram M.omega P.a L W U x y)
    (basis : Refined P C R) {c : N M} (inRow : IU4102.row R c.v y)
    (used : ∀ a, Member (scheduled P L W y c) a → TargetUsed w a) :
    Checked P L W x w c := by
  intro j jc nz
  have obs : Inspected P L W y w (readAtom c j) := by
    intro can
    have req := (actual_guard_schedule (y:=y) trees trees.height c).1
    constructor
    · exact used _ (req _ _ jc ((demand_row_members P L W y c j _).mpr ⟨nz,can,.inl rfl⟩))
    · exact used _ (req _ _ jc ((demand_row_members P L W y c j _).mpr ⟨nz,can,.inr rfl⟩))
  have sign := ((basis.signed_rows _ _).mp (((basis.rows c y).mp inRow).2 j jc nz)).2
  unfold signed at sign
  constructor
  · intro z
    rw [ite_eq_left z] at sign
    exact inspected_atom trees act sh com hx hy move obs ⟨fun _ => rfl,fun _ => sign⟩
  · intro non
    rw [ite_eq_right non] at sign
    exact inspected_atom trees act sh com hx hy move obs
      ⟨fun r => (sign r).elim,fun f => Bool.noConfusion f⟩

/-- Given an actual temporary action, freeze the complete signed row
around its output. This preserves every old pair and covers every
requested slot, including the proper ancestors of limit coordinates.
The final completion may be a different tree action. -/
theorem lock_row (trees : AddressTrees M.omega P.a L W)
    (act : TreeAction M.omega P.a L W U)
    (sh : ClosedShape P L W w) (com : Completes P.a P.I U w)
    (hx : M.mem x P.X) (hy : M.mem y P.X) (move : MovedDiagram M.omega P.a L W U x y)
    (basis : Refined P C R) {c : N M} (inRow : IU4102.row R c.v y)
    {extra : N M} (activeExtra : active P (lo extra)) :
    ∃ t, Pre w t ∧ lo w < lo t ∧ ClosedShape P L W t ∧ Completes P.a P.I U t ∧
      TargetUsed t extra ∧ OrderedGuard P L W R t c (scheduled P L W y c) ∧
      Checked P L W x t c ∧
      ∀ V z, TreeAction M.omega P.a L W V → Completes P.a P.I V t → M.mem z P.X →
        MovedDiagram M.omega P.a L W V x z → IU4102.row R c.v z := by
  let r := scheduled P L W y c
  let u := snoc r extra
  have mem : Member u extra := (snoc_member _ _ _).mpr (.inr rfl)
  have typed (j : N M) (h : j < lo u) : active P (lo (look u j)) := by
    rcases (snoc_member r extra (look u j)).mp ⟨j,h,rfl⟩ with ⟨k,l,eq⟩|eq
    · rw [← eq]
      exact (actual_guard_schedule (y:=y) trees trees.height c).2.1 k l
    · rwa [← eq]
  obtain ⟨t,pre,lt,cl,done,all⟩ := roster_extension trees act sh com typed ⟨_,mem⟩
  have use (a : N M) (h : Member r a) : TargetUsed t a :=
    all _ ((snoc_member _ _ _).mpr (.inl h))
  have verified := all_inspected trees act cl done hx hy move basis inRow use
  exact ⟨t,pre,lt,cl,done,all _ mem,⟨⟨y,inRow,rfl⟩,fun j jh => use _ ⟨j,jh,rfl⟩⟩,verified,
    fun _ _ v comp hz mov => checked_sound basis trees v hx hz comp mov verified⟩

theorem read_guard (trees : AddressTrees M.omega P.a L W)
    (act : TreeAction M.omega P.a L W U)
    (sh : ClosedShape P L W w) (com : Completes P.a P.I U w)
    (hx : M.mem x P.X) (hy : M.mem y P.X) (move : MovedDiagram M.omega P.a L W U x y)
    (basis : Refined P C R) {extra : N M} (activeExtra : active P (lo extra)) (j : N M) :
    ∃ t b : N M, Pre w t ∧ lo w < lo t ∧ ClosedShape P L W t ∧ Completes P.a P.I U t ∧
      TargetUsed t extra ∧ AgreesAt P L W x t j b := by
  let v := single j
  let c := signedWord P y v
  have h : IU4102.row R c.v y := (signed_word_exact basis y y v).mpr ⟨hy,fun _ _ => Iff.rfl⟩
  obtain ⟨t,p,l,s,done,use,_,cert,_⟩ := lock_row trees act sh com hx hy move basis h activeExtra
  have v0 : (0 : N M) < lo v := by rw [single_len]; exact next _
  have c0 : (0 : N M) < lo c := by unfold c signedWord; rw [lo_tab]; exact v0
  have z : look c 0 ≠ 0 := by rw [signed_word_read P y v v0]; exact sn _
  have key : lo (pred (look c 0)) = j := by
    rw [signed_word_read P y v v0,sign,pred_s,single_read]
    split <;> exact lo_cp _ _
  refine ⟨t,hi (pred (look c 0)),p,l,s,done,use,?_⟩
  have a := cert 0 c0 z
  rwa [key] at a

end IU4101Lock
