import IU4101ProjectedRoster
import IU4101PinnedSplitTrial

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101LimitMarkerDigits IU4101SafeRungCutoff IU4101PhysicalFreeze
open IU4101FreezeRoster IU4101FrozenAncestors IU4101ContinuationSeparation
open IU4101SingleMatching IU4101SingleTreeDock IU4101TemporaryTreeCompletion
open IU4101ClosedPathFreeze IU4101LateSlotsFresh IU4101PathPrefixTransport IU4101WholeRosterCutoff
open IU4101OrderedNumericWords IU4101ContinuationRoster IU4101LateRosterDock IU4101LimitLocation
open IU4101DistinctRows IU4101ExtractOldPaths IU4101ContinuationDenseLean IU4101ProjectedRoster
open IU4101CanonicalRawPoint IU4101PinnedSplitTrial IU4101BottomBoard IU4101RectangleGuard IU4101FiniteBasis
open IU4101FiniteTreeExtension IU4101OrdinalAlphabet IU4101PathGuardCore IU4102.Native Classical
noncomputable section
namespace IU4101PinnedCoreContinuations
universe u
variable {M : Model.{u}}
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M
set_option maxHeartbeats 160000000
set_option maxRecDepth 29000

/-- One original arbitrary Core window was chosen in the section fixing
all exact old bottom payloads. It admits a closed extension
matching every requested inherently finite continuation of every
already matched limit path on the fixed canonical source. The
lengths are chosen after the witness, with no change of window. All
requested new target slots are not assigned by this
theorem, and the final all-completions Core certificate is separate. -/
theorem actual_pinned_core_continuations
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
    ∃ (k b : N M) (y v : M.obj),
      start < S k ∧ IU4102.row R b.v y ∧
      (∀ t, IU4102.row R b.v t → M.mem t (read M U stage.v) ∧
        ∀ j : N M, j < lo bits →
          (IU4102.row P.O (look bits j).v t ↔ IU4102.row P.O (look bits j).v v)) ∧
      (∀ l : N M, TargetUsed w (cp (rankIndex P z) l) →
        read M (read M y z) l.v = read M (read M v z) l.v) ∧
      ∀ Zlen : M.obj, ∃ (s : N M) (V : M.obj),
        Pre w s ∧ ClosedShape P L W s ∧ TreeAction M.omega P.a L W V ∧ Completes P.a P.I V s ∧
        ∀ j d : N M, j < len P w → d < plus (S k) (pathLen Zlen j) →
        Meets s (slot P L W (ranked (rankRows P w) j) (read M (Out P x w false) j.v) d)
          (slot P L W (ranked (rankRows P w) j) (read M (Out P y w true) j.v) d) := by
  let x := output P Pool L W T B C E D table
  obtain ⟨V,v,k,ww,b,boardY,act,vP,move,sk,pre,cl,com,freeze,yrank,_,bottom,safe,src,tar,agree⟩ :=
    actual_pinned_split_trial trees tw data basis chart dense bank sections raw table zz za allocated hx old bits stage start
  let y := physicalBoard P.a z ChartC boardY
  have earlier : Completes P.a P.I V w :=
    fun i j h a am ra => com _ _ (meets_mono pre h) a am ra
  have yy := (basis.rows b y).mp yrank
  have r := actual_old_paths act old earlier hx vP move
  have sepBoth (t : M.obj) (flag : Bool) : (t = x ∧ flag = false) ∨ (t = v ∧ flag = true) →
      ∀ j l : N M, j < lo (chosen P w) → l < lo (chosen P w) →
      ranked (ranks P w) j = ranked (ranks P w) l →
      read M (traces P t w flag) j.v ≠ read M (traces P t w flag) l.v →
      slot P L W (ranked (ranks P w) j) (read M (traces P t w flag) j.v) k ≠
        slot P L W (ranked (ranks P w) l) (read M (traces P t w flag) l.v) k := by
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact src
    · exact tar
  have rows := projected_roster trees act old r yy.1 safe sepBoth
    (canonical_rows_separate raw table trees zz allocated old) (fun j l h hl => (agree y yrank).2.2 j l h hl)
  rw [← freeze] at rows
  refine ⟨k,b,y,v,sk,yrank,fun t h => ⟨(agree _ h).1,(agree _ h).2.1⟩,bottom,?_⟩
  intro Zlen
  let s := run P L W (rankRows P w) (Out P x w false) (Out P y w true) Zlen ww (S k) (len P w)
  obtain ⟨shape,d,dact,dcomp⟩ := actual_continuation_roster (Z:=Zlen) trees act cl com rows
  have wwpre : Pre ww s := run_extends_word P L W _ _ _ Zlen ww (S k) (len P w)
  refine ⟨s,d,structural_prefix_trans pre wwpre,shape,dact,dcomp,?_⟩
  intro j q jn qn
  rcases split_sum (S k) (pathLen Zlen j) q qn with early|⟨u,un,rfl⟩
  · exact meets_mono wwpre (rows.earlier j q jn early)
  · exact (run_membership P L W _ _ _ Zlen ww (S k) (len P w) _ _).mpr (.inr ⟨j,u,jn,un,rfl,rfl⟩)

end IU4101PinnedCoreContinuations
