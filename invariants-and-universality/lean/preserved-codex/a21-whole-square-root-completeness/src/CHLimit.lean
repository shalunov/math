import CHRun

/-! Continuity of the new bank program at the original tree parameter. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Channel
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer
open MeasureTheory
open scoped ContDiff

theorem stage_near (T : Trees) (e : Tolerances) (n : ℕ) :
    ∀ᶠ S in 𝓝 T, (path S e).T e (bits S) n = (path T e).T e (bits T) n := by
  have hc : Continuous (fun U : Trees => cut (bits U) n) :=
    continuous_pi fun i => (continuous_apply i.val).comp bits_continuous
  have ho : IsOpen ({cut (bits T) n} : Set (Word Bits n)) := isOpen_discrete _
  filter_upwards [through_local T n,(ho.preimage hc).mem_nhds
    (show cut (bits T) n ∈ ({cut (bits T) n} : Set (Word Bits n)) from Set.mem_singleton _)] with S hs he
  change (stage S e n).stage (bits S) = (stage T e n).stage (bits T)
  rw [same_stage T e hs,Phase.stage,Phase.stage,show cut (bits S) n = cut (bits T) n from he]

def toral (e : Tolerances) (T : Trees) := family (program T) e T

theorem toral_continuous (e : Tolerances) : Continuous (toral e) := by
  apply continuous_def.mpr
  intro U hU
  apply isOpen_iff_mem_nhds.mpr
  intro T hT
  obtain ⟨k,r,hr,hu⟩ := hU (toral e T) hT
  have ht : Tendsto (tail e.d) atTop (𝓝 0) := tendsto_sum_nat_add _
  obtain ⟨m,hm,hk⟩ := ((ht.eventually (gt_mem_nhds (half_pos hr))).and
    (eventually_ge_atTop k)).exists
  apply mem_of_superset (stage_near T e m)
  intro S hs
  have hh := ((path T e).tails e (bits T) m).symm
  rw [← show (path S e).T e (bits S) m = (path T e).T e (bits T) m from hs] at hh
  exact hu _ ((hh.trans ((path S e).tails e (bits S) m)).mono (hk.trans (e.order m))
    (by change tail e.d m < r / 2 at hm; linarith))

theorem toral_law (e : Tolerances) :
    Continuous (toral e) ∧ ∀ T, let f := toral e T
      ContDiff ℝ ∞ f.up ∧ ContDiff ℝ ∞ f.rev ∧ LeftInverse f.rev f.up ∧
      LeftInverse f.up f.rev ∧ MeasurePreserving f.torus area area ∧
      MeasurePreserving f.torus.symm area area ∧ ∀ n,
      Both (e.K n) (tail e.d n) ((path T e).T e (bits T) n) f :=
  ⟨toral_continuous e,fun T =>
    ⟨(toral e T).smooth,(toral e T).rsmooth,(toral e T).left,(toral e T).right,
     (toral e T).law,(toral e T).rlaw,fun n => (path T e).tails e _ n⟩⟩

end ToralAbC.Nested.Channel
