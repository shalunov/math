import IU4101WholeRosterCutoff
import IU4101TemporaryCoreGuard
import IU4101LateSlotsFresh

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101PhysicalFreeze IU4101FreezeRoster IU4101FrozenAncestors
open IU4101SingleMatching IU4101SingleTreeDock IU4101TemporaryTreeCompletion IU4101ClosedPathFreeze
open IU4101WholeRosterCutoff IU4101ExtractOldPaths IU4101TemporaryCoreGuard IU4101LimitLocation
open IU4101SafeRungCutoff IU4101LimitMarkerDigits IU4101LateSlotsFresh
open IU4101PathGuardCore IU4101OrderedNumericWords IU4102.Native Classical
noncomputable section
namespace IU4101FrozenCoreTrial
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 95000000
set_option maxRecDepth 23000

def pathTarget (P : RawPlan M) (w c j : N M) :=
  cp (lo (lo (pairAt P w j))) (cp (hi (hi (pairAt P w j))) c)

theorem path_target_code (P : RawPlan M) {w c j : Γ → N M}
    (dw : Num A w) (dc : Num A c) (dj : Num A j) :
    Num A (fun t => pathTarget P (w t) (c t) (j t)) :=
  let b := pair_at_code P dw dj
  b.lo.lo.cp (b.hi.hi.cp dc)

def targets (P : RawPlan M) (w c : N M) :=
  tab (lo (chosen P w)) (pathTarget P w c)

theorem target_read (P : RawPlan M) (w c : N M) {j : N M}
    (hj : j < lo (chosen P w)) :
    look (targets P w c) j = pathTarget P w c j :=
  look_tab (graph_exists (path_target_code P (Num.const w) (Num.const c) (Num.norm (V.root M)))) hj

theorem target_ranks {P : RawPlan M} {L W : M.obj} {w c : N M} (old : ClosedShape P L W w)
    (j : N M) (hj : j < lo (targets P w c)) :
    active P (lo (look (targets P w c) j)) ∧ IU4102.lim (rank P.I (lo (look (targets P w c) j))) := by
  have f : j < lo (chosen P w) := (show lo (targets P w c) = lo (chosen P w) from lo_tab _ _) ▸ hj
  rw [target_read P w c f,pathTarget,lo_cp]
  obtain ⟨m,l⟩ := limit_match_reads P w f
  exact ⟨old.2.2 _ _ m,l⟩

/-- Exact pre-placement stage for an arbitrary actual Core row.
The original temporary action, all old paths, one common true
cutoff and the closed augmented match are built from the old
matching. The chosen nonempty signed guard preserves every frozen
target prefix. It is not asserted that its other new coordinates
have yet been realized by a finite matching. -/
theorem actual_frozen_core_trial
    {P : RawPlan M} {L C E Q W T A G K Z B F' SS Y p R U C' x : M.obj}
    (trees : AddressTrees M.omega P.a L W)
    (tw : IU4102.tower M.omega P.a L C E Q)
    (data : FixedDiagram M.omega P.a L C E Q W T A G K Z P.X B F' SS Y p P.O)
    (basis : Refined P C' R) (bank : OpensDense P R U) (hx : M.mem x P.X)
    {w : N M} (old : ClosedShape P L W w) (bits stage start : N M) :
    ∃ (V v : M.obj) (c ww b : N M) (y : M.obj),
      TreeAction M.omega P.a L W V ∧ M.mem v P.X ∧ MovedDiagram M.omega P.a L W V x v ∧
      start < c ∧ Pre w ww ∧ ClosedShape P L W ww ∧ Completes P.a P.I V ww ∧
      ww = append w (freezeRoster P L W (ranks P w) (traces P x w false)
        (traces P v w true) c (lo (chosen P w))) ∧ IU4102.row R b.v y ∧
      (∀ a j d : N M, a < lo (touchedRanks w) → j < lo (chosen P w) → c ≤ d →
        Safe (rank P.I (look (touchedRanks w) a))
          (rank P.I (rungIndex P L (ranked (ranks P w) j) d))) ∧
      ∀ t, IU4102.row R b.v t → IU4102.row U stage.v t ∧
        (∀ j : N M, j < lo bits →
          (IU4102.row P.O (look bits j).v t ↔ IU4102.row P.O (look bits j).v v)) ∧
        ∀ j k : N M, j < lo (chosen P w) → k < c →
          read M (rawPath (rank P.I (ranked (ranks P w) j)) t (hi (hi (pairAt P w j)))) k.v =
          read M (rawPath (rank P.I (ranked (ranks P w) j)) v (hi (hi (pairAt P w j)))) k.v := by
  obtain ⟨V,a,done⟩ := actual_temporary_completion trees old
  obtain ⟨f,g,_,_,fd,_⟩ := data.reindex P.H P.hw trees.height trees.ladders tw a
  obtain ⟨v,fv⟩ := IU4103.total g hx
  have vx := (IU4103.typed g fv).2
  have mv := ((fd x v).mp fv).2
  have rows := actual_old_paths a old done hx vx mv
  obtain ⟨c,sc,rankSafe,_,_⟩ := actual_common_cutoff data trees old rows start
  obtain ⟨pre,closed,preserves⟩ := actual_closed_freeze_extension trees a old done rows c
  obtain ⟨b,y,ry,forces⟩ := actual_core_guard basis bank vx bits (targets P w c) stage (target_ranks old)
  refine ⟨V,v,c,_,b,y,a,vx,mv,sc,pre,closed,preserves,rfl,ry,rankSafe,?_⟩
  intro t ht
  obtain ⟨hit,matchBits,paths⟩ := forces t ht
  refine ⟨hit,matchBits,fun j k hj hk => ?_⟩
  have h : j < lo (targets P w c) := (show lo (targets P w c) = lo (chosen P w) from lo_tab _ _).symm ▸ hj
  have e := paths j k h
  rw [target_read P w c hj,pathTarget,hi_cp,hi_cp,lo_cp,lo_cp] at e
  rw [rank_reads P w hj]
  exact e hk

end IU4101FrozenCoreTrial
