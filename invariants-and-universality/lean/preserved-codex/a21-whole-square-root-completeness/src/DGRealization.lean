import DGBook

/-! The changed book uses its own exact C-infinity forward and inverse
bounds, including its own choice of repetition counts. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.DualGauge
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel
open TraceGauge
open MeasureTheory
open scoped ContDiff
variable (T : Trees) (e : Tolerances)

abbrev route := (alternate T).path e
abbrev phaseAt (n : ℕ) := (route T e).phase e n

def advanceWith (n : ℕ)
    (f : ∀ a s, List (Pos × Pos × Pos) → Words Bits n a s) (P : Phase Bits n) :=
  let m := Instruction.move P (f P.a P.s P.past).instruction e
  m.nextPhase (m.late e)

theorem recurrence (n : ℕ) : phaseAt T e (n+1) =
    advanceWith e n (changeAt T (config T n) n) (phaseAt T e n) :=
  (route T e).recurrence e n

theorem same_phase {S : Trees} {n : ℕ} (h : through S T n) :
    phaseAt S e n = phaseAt T e n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [recurrence,recurrence,local_change h,ih h.before]

theorem actual_size (n : ℕ) : (phaseAt T e n).s.val = Scale.rows n (Variable.rank T n) := by
  induction n with
  | zero => exact Scale.initial.symm
  | succ n ih =>
    let P := phaseAt T e n
    have hp : P.s.val = Scale.rows n (config T n).r := ih
    have he : (phaseAt T e (n+1)).s.val =
        P.s.val * (changeAt T (config T n) n P.a P.s P.past).ratio.val := by
      rw [recurrence]
      rfl
    rw [he,changeAt,dite_eq_left hp]
    exact ((config T n).frame n P.a P.s ih).output

def actual (n : ℕ) : Bank n (phaseAt T e n).a (phaseAt T e n).s :=
  ⟨(config T n).frame n _ _ (actual_size T e n)⟩

theorem actual_entry (n : ℕ) :
    (alternate T).entry e n = words T (actual T e n) (phaseAt T e n).past :=
  dite_eq_left (actual_size T e n)

theorem near (n : ℕ) :
    ∀ᶠ S in 𝓝 T, (route S e).T e (bits S) n = (route T e).T e (bits T) n := by
  have hc : Continuous (fun U : Trees => cut (bits U) n) :=
    continuous_pi fun i => (continuous_apply i.val).comp bits_continuous
  have ho : IsOpen ({cut (bits T) n} : Set (Word Bits n)) := isOpen_discrete _
  filter_upwards [through_local T n,(ho.preimage hc).mem_nhds
    (show cut (bits T) n ∈ ({cut (bits T) n} : Set (Word Bits n)) from Set.mem_singleton _)] with S hs he
  change (phaseAt S e n).stage (bits S) = (phaseAt T e n).stage (bits T)
  rw [same_phase T e hs,Phase.stage,Phase.stage,show cut (bits S) n = cut (bits T) n from he]

def realized (e : Tolerances) (T : Trees) := family (alternate T) e T

theorem continuous_realized : Continuous (realized e) := by
  apply continuous_def.mpr
  intro U hU
  apply isOpen_iff_mem_nhds.mpr
  intro T hT
  obtain ⟨k,r,hr,hu⟩ := hU (realized e T) hT
  have ht : Tendsto (tail e.d) atTop (𝓝 0) := tendsto_sum_nat_add _
  obtain ⟨m,hm,hk⟩ := ((ht.eventually (gt_mem_nhds (half_pos hr))).and
    (eventually_ge_atTop k)).exists
  apply mem_of_superset (near T e m)
  intro S hs
  have hh := ((route T e).tails e (bits T) m).symm
  rw [← show (route S e).T e (bits S) m = (route T e).T e (bits T) m from hs] at hh
  exact hu _ ((hh.trans ((route S e).tails e (bits S) m)).mono (hk.trans (e.order m))
    (by change tail e.d m < r / 2 at hm; linarith))

theorem smooth_actual :
    Continuous (realized e) ∧ ∀ T, let f := realized e T
      ContDiff ℝ ∞ f.up ∧ ContDiff ℝ ∞ f.rev ∧ LeftInverse f.rev f.up ∧
      LeftInverse f.up f.rev ∧ MeasurePreserving f.torus area area ∧
      MeasurePreserving f.torus.symm area area ∧ ∀ n,
      Both (e.K n) (tail e.d n) ((route T e).T e (bits T) n) f :=
  ⟨continuous_realized e,fun T =>
    ⟨(realized e T).smooth,(realized e T).rsmooth,(realized e T).left,(realized e T).right,
     (realized e T).law,(realized e T).rlaw,fun n => (route T e).tails e _ n⟩⟩

end ToralAbC.Nested.DualGauge
