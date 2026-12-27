import DGNativeAncestorRead
import DGNativeMixedTransport
import DDNativePhysicalWeak
namespace ToralAbC.Nested.DualGauge
open MeasureTheory Filter Topology
open Symbolic Branch Variable
open Symbolic.Decoration
open Descent.Shift
noncomputable section
local instance : MeasurableSpace Letter := borel Letter
local instance : BorelSpace Letter := ⟨rfl⟩

theorem reflected_joins_torus_probability (T : Trees) (e : Tolerances)
    (j k : ∀ n, Row T n) :
    ∃ (η : ProbabilityMeasure Paired.TapePair) (φ : Nat → Nat),
      StrictMono φ ∧ Tendsto (Paired.reflectedLevels T e j k ∘ φ) atTop (𝓝 η) ∧
      MeasurePreserving Paired.counterShift (η : Measure Paired.TapePair) (η : Measure Paired.TapePair) ∧
      η.map Prod.fst = Native.torusProbability T e ∧ η.map Prod.snd = Native.torusProbability T e ∧
      (∀ᵐ x ∂(Native.torusProbability T e : Measure (Tape Letter)), Paired.paths T e x) := by
  have hw := Native.physical_weak_limit T e
  have h : Tendsto (Paired.mixedLevels T e (Native.uniformStageWeight T e)
      (Native.uniformStageWeight_sum T e) ∘ id) atTop (𝓝 (Native.torusProbability T e)) := by
    apply hw.congr'
    exact Eventually.of_forall (Native.stageProbability_eq_mixedLevels T e)
  exact Paired.reflected_subseq_matches_mixed T e j k (Native.uniformStageWeight T e)
    (Native.uniformStageWeight_sum T e) strictMono_id h

def positiveSource (T : Trees) : ∀ n, Row T n
  | 0 => Paired.zeroRows T 0
  | n+1 => origin T n

def positiveTarget (T : Trees) (g : Nat → Branch.Vector) : ∀ n, Row T n
  | 0 => Paired.zeroRows T 0
  | n+1 => shiftedOrigin T g n

theorem reflected_branch_torus_probability (T : Trees) (e : Tolerances)
    (hb : HasBranch T) :
    ∃ g : Nat → Branch.Vector,
      (∀ t, parity (g t) = 1) ∧
      (∀ t, ∀ᶠ n in atTop, ∃ ht : t+1 ≤ Variable.rank T n,
        present T n t (g t) ∧ responds T ht (positiveSource T (n+1)) (positiveTarget T g (n+1)) (g t)) ∧
      ∃ (η : ProbabilityMeasure Paired.TapePair) (φ : Nat → Nat),
        StrictMono φ ∧ Tendsto (Paired.reflectedLevels T e (positiveSource T) (positiveTarget T g) ∘ φ) atTop (𝓝 η) ∧
        MeasurePreserving Paired.counterShift (η : Measure Paired.TapePair) (η : Measure Paired.TapePair) ∧
        η.map Prod.fst = Native.torusProbability T e ∧ η.map Prod.snd = Native.torusProbability T e ∧
        (∀ᵐ x ∂(Native.torusProbability T e : Measure (Tape Letter)), Paired.paths T e x) := by
  obtain ⟨g,hle,hco,hp⟩ := (odd_iff T).mpr hb
  refine ⟨g,hp,?_,reflected_joins_torus_probability T e (positiveSource T) (positiveTarget T g)⟩
  intro t
  filter_upwards [eventual_rank T (t+1),(eventual_level T t (g t)).mp (hle t)] with n ht hg
  exact ⟨ht,hg,shift_responds T g hco ht⟩
end
end ToralAbC.Nested.DualGauge
