import IU4101FrozenCoreTrial

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101PhysicalFreeze IU4101FreezeRoster IU4101FrozenAncestors
open IU4101SingleMatching IU4101SingleTreeDock IU4101TemporaryTreeCompletion IU4101ClosedPathFreeze
open IU4101WholeRosterCutoff IU4101ExtractOldPaths IU4101TemporaryCoreGuard IU4101LimitLocation
open IU4101SafeRungCutoff IU4101LimitMarkerDigits IU4101LateSlotsFresh IU4101FrozenCoreTrial
open IU4101PathGuardCore IU4101OrderedNumericWords IU4102.Native Classical
noncomputable section
namespace IU4101FrozenSplitTrial
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 120000000
set_option maxRecDepth 24000

/-- Freeze strictly beyond the actual separating slots on both sides
of the old match before asking the original dense bank for the
next guard. The separating slot itself is within the preserved
prefix, not a supplied split hypothesis. -/
theorem actual_split_trial
    {P : RawPlan M} {L C E Q W T A G K Z B F' SS Y p R U C' x : M.obj}
    (trees : AddressTrees M.omega P.a L W)
    (tw : IU4102.tower M.omega P.a L C E Q)
    (data : FixedDiagram M.omega P.a L C E Q W T A G K Z P.X B F' SS Y p P.O)
    (basis : Refined P C' R) (bank : OpensDense P R U) (hx : M.mem x P.X)
    {w : N M} (old : ClosedShape P L W w) (bits stage start : N M) :
    ∃ (V v : M.obj) (k ww b : N M) (y : M.obj),
      let c := S k
      TreeAction M.omega P.a L W V ∧ M.mem v P.X ∧ MovedDiagram M.omega P.a L W V x v ∧
      start < c ∧ Pre w ww ∧ ClosedShape P L W ww ∧ Completes P.a P.I V ww ∧
      ww = append w (freezeRoster P L W (ranks P w) (traces P x w false)
        (traces P v w true) c (lo (chosen P w))) ∧ IU4102.row R b.v y ∧
      (∀ a j d : N M, a < lo (touchedRanks w) → j < lo (chosen P w) → c ≤ d →
        Safe (rank P.I (look (touchedRanks w) a))
          (rank P.I (rungIndex P L (ranked (ranks P w) j) d))) ∧
      (∀ j l : N M, j < lo (chosen P w) → l < lo (chosen P w) →
        ranked (ranks P w) j = ranked (ranks P w) l →
        read M (traces P x w false) j.v ≠ read M (traces P x w false) l.v →
        slot P L W (ranked (ranks P w) j) (read M (traces P x w false) j.v) k ≠
          slot P L W (ranked (ranks P w) l) (read M (traces P x w false) l.v) k) ∧
      (∀ j l : N M, j < lo (chosen P w) → l < lo (chosen P w) →
        ranked (ranks P w) j = ranked (ranks P w) l →
        read M (traces P v w true) j.v ≠ read M (traces P v w true) l.v →
        slot P L W (ranked (ranks P w) j) (read M (traces P v w true) j.v) k ≠
          slot P L W (ranked (ranks P w) l) (read M (traces P v w true) l.v) k) ∧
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
  obtain ⟨k,sk,safe,sepX,sepY⟩ := actual_common_cutoff data trees old rows start
  let c := S k
  obtain ⟨pre,closed,preserves⟩ := actual_closed_freeze_extension trees a old done rows c
  obtain ⟨b,y,ry,forces⟩ := actual_core_guard basis bank vx bits (targets P w c) stage (target_ranks old)
  refine ⟨V,v,k,_,b,y,a,vx,mv,IU823FO.trans sk (next k),pre,closed,preserves,rfl,ry,?_,?_,?_,?_⟩
  · exact fun j l d a' b' h => safe j l d a' b' (ll (le_of_lt (next k)) h)
  · intro j l jh lh r ne
    have p := sepX j l k jh lh (refl k) r ne
    exact p
  · intro j l jh lh r ne
    have p := sepY j l k jh lh (refl k) r ne
    exact p
  intro t ht
  obtain ⟨hit,matchBits,paths⟩ := forces t ht
  refine ⟨hit,matchBits,fun j k hj hk => ?_⟩
  have h : j < lo (targets P w c) := (show lo (targets P w c) = lo (chosen P w) from lo_tab _ _).symm ▸ hj
  have e := paths j k h
  rw [target_read P w c hj,pathTarget,hi_cp,hi_cp,lo_cp,lo_cp] at e
  rw [rank_reads P w hj]
  exact e hk

end IU4101FrozenSplitTrial
