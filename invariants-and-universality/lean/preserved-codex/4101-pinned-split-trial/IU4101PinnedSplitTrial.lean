import IU4101OriginalBottomPins
import IU4101GuardBeforeCore

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101PhysicalFreeze IU4101FreezeRoster IU4101FrozenAncestors
open IU4101SingleMatching IU4101SingleTreeDock IU4101TemporaryTreeCompletion IU4101ClosedPathFreeze
open IU4101WholeRosterCutoff IU4101ExtractOldPaths IU4101TemporaryCoreGuard IU4101LimitLocation
open IU4101SafeRungCutoff IU4101LimitMarkerDigits IU4101LateSlotsFresh IU4101FrozenCoreTrial
open IU4101CanonicalRawPoint IU4101CanonicalBottomMatches IU4101OriginalBottomPins IU4101GuardBeforeCore
open IU4101FiniteTreeExtension IU4101BottomBoard IU4101RectangleGuard IU4101FiniteBasis
open IU4101PathGuardCore IU4101OrderedNumericWords IU4102.Native Classical
noncomputable section
namespace IU4101PinnedSplitTrial
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 120000000
set_option maxRecDepth 24000

/-- Use the genuine dense-open section fixing the entire old bottom
payloads as well as both old path prefixes, and preserve all
already fixed original coordinate tests. The new prototype is
obtained from the same actual Core and the actual old matching. -/
theorem actual_pinned_split_trial
    {P : RawPlan M} {L C E Q W T A G K Z B F' SS Y p R U C' Pool KP D z CoreQ CoreD ChartG ChartC : M.obj}
    (trees : AddressTrees M.omega P.a L W)
    (tw : IU4102.tower M.omega P.a L C E Q)
    (data : FixedDiagram M.omega P.a L C E Q W T A G K Z P.X B F' SS Y p P.O)
    (basis : Refined P C' R)
    (chart : Chart P.X R ChartG ChartC) (dense : DenseChart ChartG)
    (bank : RowBank P R z ChartG ChartC CoreD U CoreQ)
    (sections : IU311Internal.RawGoodSections M M.omega CoreQ Pool)
    (raw : IU311Internal.Raw M Pool KP) (table : Real M) (zz : IU4102.void z)
    (za : M.mem z P.a)
    (allocated : ∀ i n j : M.obj, IU4102.rel L i n j → TripleRank M.omega P.a z j)
    (hx : M.mem (output P Pool L W T B C E D table) P.X)
    {w : N M} (old : ClosedShape P L W w) (bits stage start : N M) :
    let x := output P Pool L W T B C E D table
    ∃ (V v : M.obj) (k ww b : N M) (boardY : M.obj),
      let y := physicalBoard P.a z ChartC boardY
      let c := S k
      TreeAction M.omega P.a L W V ∧ M.mem v P.X ∧ MovedDiagram M.omega P.a L W V x v ∧
      start < c ∧ Pre w ww ∧ ClosedShape P L W ww ∧ Completes P.a P.I V ww ∧
      ww = append w (freezeRoster P L W (ranks P w) (traces P x w false)
        (traces P v w true) c (lo (chosen P w))) ∧ IU4102.row R b.v y ∧
      goodBoard ChartG boardY ∧
      (∀ l : N M, TargetUsed w (cp (IU4101OrdinalAlphabet.rankIndex P z) l) →
        read M (read M y z) l.v = read M (read M v z) l.v) ∧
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
      ∀ t, IU4102.row R b.v t → M.mem t (read M U stage.v) ∧
        (∀ j : N M, j < lo bits →
          (IU4102.row P.O (look bits j).v t ↔ IU4102.row P.O (look bits j).v v)) ∧
        ∀ j k : N M, j < lo (chosen P w) → k < c →
          read M (rawPath (rank P.I (ranked (ranks P w) j)) t (hi (hi (pairAt P w j)))) k.v =
          read M (rawPath (rank P.I (ranked (ranks P w) j)) v (hi (hi (pairAt P w j)))) k.v := by
  let x := output P Pool L W T B C E D table
  obtain ⟨V,a,done⟩ := actual_temporary_completion trees old
  obtain ⟨f,g,_,_,fd,_⟩ := data.reindex P.H P.hw trees.height trees.ladders tw a
  obtain ⟨v,fv⟩ := IU4103.total g hx
  have vx := (IU4103.typed g fv).2
  have mv := ((fd x v).mp fv).2
  have rows := actual_old_paths a old done hx vx mv
  obtain ⟨k,sk,safe,sepX,sepY⟩ := actual_common_cutoff data trees old rows start
  let c := S k
  obtain ⟨pre,closed,preserves⟩ := actual_closed_freeze_extension trees a old done rows c
  obtain ⟨h,hv,forces⟩ := pre_guard basis vx bits (targets P w c) (target_ranks old)
  obtain ⟨board,gb,ev,br⟩ := original_board chart za zz vx
  obtain ⟨sm,sub,n0,xp,charge,inj,marks⟩ :=
    actual_bottom_pins raw table trees zz allocated za hx vx a mv gb.1 br old done
  obtain ⟨Y,gy,eqold,b,ry,into⟩ := next_pinned_signed_guard P basis za zz chart dense bank sections
    sm sub n0 xp charge inj gb marks h stage (ev.symm ▸ hv)
  refine ⟨V,v,k,_,b,Y,a,vx,mv,IU823FO.trans sk (next k),pre,closed,preserves,rfl,ry,gy,?_,?_,?_,?_,?_⟩
  · intro l oldL
    have g := eqold (S l).v ((mark_exact P z w _).mpr ⟨l,rfl,oldL⟩)
    have gb' := marks (S l).v ((mark_exact P z w _).mpr ⟨l,rfl,oldL⟩)
    have e := g.trans gb'.symm
    unfold physicalBoard
    rw [patch_read_same za,← br,read_old (bottom_roster_actual Y).1 ((bottom_roster_actual Y).2 l),
      read_old (bottom_roster_actual board).1 ((bottom_roster_actual board).2 l),bottomDatum,bottomDatum,e]
  · exact fun j l d a' b' h => safe j l d a' b' (ll (le_of_lt (next k)) h)
  · intro j l jh lh r ne
    have p := sepX j l k jh lh (refl k) r ne
    exact p
  · intro j l jh lh r ne
    have p := sepY j l k jh lh (refl k) r ne
    exact p
  intro t ht
  obtain ⟨signed,hit⟩ := into t ht
  obtain ⟨matchBits,paths⟩ := forces t signed
  refine ⟨hit,matchBits,fun j k hj hk => ?_⟩
  have h : j < lo (targets P w c) := (show lo (targets P w c) = lo (chosen P w) from lo_tab _ _).symm ▸ hj
  have e := paths j k h
  rw [target_read P w c hj,pathTarget,hi_cp,hi_cp,lo_cp,lo_cp] at e
  rw [rank_reads P w hj]
  exact e hk

end IU4101PinnedSplitTrial
