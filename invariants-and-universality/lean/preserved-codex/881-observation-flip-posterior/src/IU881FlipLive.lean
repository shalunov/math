import IU881FlipRecovery
import IU891BudgetUnion
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU821FO IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M) {b : N M}
variable {W P Q : Real M → M.obj}
open IU222FO.CertifiedRecoding

attribute [local instance] IU891.Timed.structureOf

/-- Compare only the actual lifted fair law with the native cut at
the literal pullback, at every positive internal rational. -/
theorem lifted_strict_iff (m : NativeFair M μ)
    (u : IU.SmallTests.BorelSet E (bits M) M.omega) (q : QPos M) :
    IU.SmallTests.PositiveAt (lawLift M (translatedFamily M) μ) E q.num.v q.den.v ↔
      cutHas (read M μ (IU862.Native.Bridge.pull M E)) q := by
  have b := (IU891.Timed.borel_iff (IU891.Timed.graph_cantor M)).mpr u
  have x : M.mem E (translatedFamily M) := ((translated_borel M).2 _).mpr b
  have a := m.1.1.2 _ (IU862.Native.Bridge.pull_borel E b)
  rw [IU891.Timed.positive_iff,← marked_pos a q,← cut_app]
  constructor
  · rintro ⟨v,h,t⟩
    rwa [(lawLift_app μ x v).mp h] at t
  exact fun t => ⟨_,(lawLift_app μ x _).mpr rfl,t⟩

def missedLive := ClopenDiff M (IU882.C M) (liveTape d)

theorem missed_live_borel : M.mem (missedLive d) (ActualBorel M) :=
  (actualBorel_sigma M).2.2.1 _ (live_borel _ _ _)

theorem missed_live_cover (k : N M) :
    ∃ U, M.mem U (ActualBorel M) ∧ M.sub (missedLive d) U ∧
      ¬ cutHas (read M d.μ U) (dyQ k 0) := by
  let b := liftSet M (missedLive d)
  have sb : M.sub b (bits M) := fun t h => (bits_spec _).mpr ((liftSet_spec _ _).mp h).1
  have f : Fair M (fun z => ¬ M.mem (IU862.Native.Bridge.encode z) b) := by
    apply d.e.1.mono
    intro z v
    rw [show b = liftSet M (missedLive d) from rfl,liftSet_real,missedLive,clopenDiff_spec]
    have h : Region M (fun x => ∃ i, live M d.G d.B i x) :=
      tape_ex (F:=live M d.G d.B) (fun i w => liveD' _ _ i w)
    exact fun t => t.2 ((tapeSet_real h z).mpr v)
  obtain ⟨U,u,s,r⟩ := IU891.Timed.Budget.cover d.m.2 sb f k
  have v := (IU891.Timed.borel_iff (IU891.Timed.graph_cantor M)).mpr u
  refine ⟨_,IU862.Native.Bridge.pull_borel U v,?_,fun h =>
    r ((lifted_strict_iff d.m u (dyQ k 0)).mpr h)⟩
  intro t h
  obtain ⟨z,rfl⟩ := (IU882.C_spec _).mp (((actualBorel_spec _).mp (missed_live_borel d)).1 _ h)
  exact (pull_real _ _).mpr (s _ ((liftSet_real _ _).mpr h))

theorem missed_live_zero : read M d.μ (missedLive d) = M.empty := by
  have a := missed_live_borel d
  have c := d.m.1.1.2 _ a
  apply numerical_cut_ext c (numerical_zero M)
  intro q
  obtain ⟨U,u,h,b⟩ := missed_live_cover d q.den
  exact iff_of_false (fun z => b (probability_mono d.m.1 a u h _
    (numerical_cut_down c z (mesh_small q)))) (M.empty_spec _)

theorem live_tape_full : read M d.μ (liveTape d) = CutOne M := by
  have h : M.mem (liveTape d) (ActualBorel M) := live_borel _ _ _
  have a := probability_complement_sum d.m.1 h
  change CutAdd M (read M d.μ (liveTape d)) (read M d.μ (missedLive d)) = CutOne M at a
  rwa [missed_live_zero,cut_add_zero (d.m.1.1.2 _ h)] at a

theorem flip_core_full (n : N M) : read M d.μ (flipCore d n) = CutOne M := by
  have h : M.mem (liveTape d) (ActualBorel M) := live_borel _ _ _
  have v := (flip_mass d.m n h).trans (live_tape_full d)
  exact (conull_meet d.m h (flip_borel n h) v).symm.trans (live_tape_full d)

end IU881.Freeze
