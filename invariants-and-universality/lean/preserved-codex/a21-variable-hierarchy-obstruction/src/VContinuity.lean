import VBook

/-! Compatibility across the different books, through the exact phase recursion.
Every initial segment is locally constant at every original input tree. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Variable
open Graded Scheduled Symbolic Branch History

open MeasureTheory
open scoped ContDiff

def through (S T : Trees) (n : ℕ) := ∀ i < n, label S i = label T i

theorem through_local (T : Trees) (n : ℕ) : ∀ᶠ S in 𝓝 T, through S T n := by
  induction n with
  | zero => exact Eventually.of_forall fun _ i hi => False.elim (Nat.not_lt_zero _ hi)
  | succ n ih =>
    filter_upwards [ih,active_local T (n+1)] with S hs ha
    intro i hi
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl|h
    · exact congrArg node ha
    · exact hs i h

variable {S T : Trees} {n : ℕ}

theorem through.before (h : through S T (n+1)) : through S T n :=
  fun i hi => h i (Nat.lt_succ_of_lt hi)

theorem through.rank_eq (h : through S T n) : rank S n = rank T n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rank,rank,ih h.before,h n (Nat.lt_succ_self _)]

theorem through.same (h : through S T (n+1)) : config S n = config T n := by
  have he : history S (n+1) = history T (n+1) :=
    congrArg List.ofFn (funext fun i : Fin (n+1) => h _ i.isLt)
  unfold config budget
  simp only [he,h.rank_eq,h.before.rank_eq]

def advance (C : Config) (e : Tolerances) (n : ℕ) (P : Phase Bits n) :=
  let W := C.stepWords n P.a P.s P.past
  let m := Instruction.move P W.instruction e
  m.nextPhase (m.late e)

theorem phase_step (T : Trees) (e : Tolerances) (n : ℕ) :
    phase T e (n+1) = advance (config T n) e n (phase T e n) :=
  (run T e).recurrence e n

theorem through.phase_eq (h : through S T n) (e : Tolerances) : phase S e n = phase T e n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [phase_step,phase_step,h.same,ih h.before]

theorem local_stage (T : Trees) (e : Tolerances) (n : ℕ) :
    ∀ᶠ S in 𝓝 T, (run S e).T e (bits S) n = (run T e).T e (bits T) n := by
  have hc : Continuous (fun U : Trees => cut (bits U) n) :=
    continuous_pi fun i => (continuous_apply i.val).comp bits_continuous
  have ho : IsOpen ({cut (bits T) n} : Set (Word Bits n)) := isOpen_discrete _
  filter_upwards [through_local T n,(ho.preimage hc).mem_nhds
    (show cut (bits T) n ∈ ({cut (bits T) n} : Set (Word Bits n)) from Set.mem_singleton _)] with S hs he
  change (phase S e n).stage (bits S) = (phase T e n).stage (bits T)
  rw [hs.phase_eq e,Phase.stage,Phase.stage,show cut (bits S) n = cut (bits T) n from he]

def limit (e : Tolerances) (T : Trees) := family (book T) e T

theorem limit_continuous (e : Tolerances) : Continuous (limit e) := by
  apply continuous_def.mpr
  intro U hU
  apply isOpen_iff_mem_nhds.mpr
  intro T hT
  obtain ⟨k,r,hr,hu⟩ := hU (limit e T) hT
  have ht : Tendsto (tail e.d) atTop (𝓝 0) := tendsto_sum_nat_add _
  obtain ⟨m,hm,hk⟩ := ((ht.eventually (gt_mem_nhds (half_pos hr))).and
    (eventually_ge_atTop k)).exists
  apply mem_of_superset (local_stage T e m)
  intro S hs
  have hh := ((run T e).tails e (bits T) m).symm
  rw [← show (run S e).T e (bits S) m = (run T e).T e (bits T) m from hs] at hh
  exact hu _ ((hh.trans ((run S e).tails e (bits S) m)).mono (hk.trans (e.order m))
    (by change tail e.d m < r / 2 at hm; linarith))

theorem smooth_realization (e : Tolerances) :
    Continuous (limit e) ∧ ∀ T, let f := limit e T
      ContDiff ℝ ∞ f.up ∧ ContDiff ℝ ∞ f.rev ∧ LeftInverse f.rev f.up ∧
      LeftInverse f.up f.rev ∧ MeasurePreserving f.torus area area ∧
      MeasurePreserving f.torus.symm area area ∧ ∀ n,
      Both (e.K n) (tail e.d n) ((run T e).T e (bits T) n) f :=
  ⟨limit_continuous e,fun T =>
    ⟨(limit e T).smooth,(limit e T).rsmooth,(limit e T).left,(limit e T).right,
     (limit e T).law,(limit e T).rlaw,fun n => (run T e).tails e _ n⟩⟩

end ToralAbC.Nested.Variable
