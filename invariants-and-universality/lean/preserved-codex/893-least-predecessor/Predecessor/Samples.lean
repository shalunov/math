import Predecessor.Programs
/-! Limsup in one fixed sample cylinder. No independence between the
chosen successful pieces at different levels is used. -/
open Set MeasureTheory
open scoped Classical ENNReal Topology
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape Word tapePrefix prefix_length rawCylinder)
open InvariantsUniversality.Chapter8.MissingMass (join split split_join join_continuous)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open FirstJump.Prescribed (OneGeneric)
open FirstJump.Shifted (High density)
noncomputable section
namespace LeastPred
variable {A G R V S : Tape} {i j k n : ℕ}
set_option maxHeartbeats 900000
set_option maxRecDepth 3500

open Filter (atTop frequently_atTop)
variable {W : Word} {E : Set Tape} {T : ℕ → Set Tape}

def Large (W : Word) (T : Set Tape) :=
  T ⊆ rawCylinder W ∧ MeasurableSet T ∧
    (9 / 10 : ℝ) * fairHaar.real (rawCylinder W) < fairHaar.real T

theorem limsup_mass (t : ∀ n, Large W (T n)) :
    (9 / 10 : ℝ) * fairHaar.real (rawCylinder W) ≤
      fairHaar.real {r | ∃ᶠ n in atTop, r ∈ T n} := by
  let Q := fun n => ⋃ m ≥ n, T m
  have anti : Antitone Q := by
    intro l n d
    exact iUnion₂_subset fun m e => subset_biUnion_of_mem (le_trans d e)
  have m : ∀ n, MeasurableSet (Q n) := fun _ =>
    MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => (t i).2.1
  have v : {r | ∃ᶠ n in atTop, r ∈ T n} = ⋂ n, Q n := by
    ext r
    simp only [Set.mem_ofPred_eq,frequently_atTop,mem_iInter,Q,mem_iUnion,exists_prop]
  rw [v,Measure.real,Measure.real,← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _),
    anti.measure_iInter (fun n => (m n).nullMeasurableSet) ⟨0,measure_ne_top _ _⟩]
  exact le_iInf fun i => (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr
    ((t i).2.2.le.trans (measureReal_mono (show T i ⊆ Q i from fun _ h =>
      mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨le_rfl,h⟩⟩) (measure_ne_top _ _)))

theorem limsup_hits (p : MeasurableSet E) (h : High W E) (t : ∀ n, Large W (T n)) :
    ∃ r ∈ E, ∃ᶠ n in atTop, r ∈ T n := by
  by_contra! k
  have d : {r | ∃ᶠ n in atTop, r ∈ T n} ⊆ rawCylinder W \ E := by
    intro r v
    obtain ⟨m,_,z⟩ := frequently_atTop.mp v 0
    exact ⟨(t m).1 z,fun e => v (k r e)⟩
  have q := (limsup_mass t).trans (measureReal_mono d)
  have l := measureReal_inter_add_sdiff (μ:=fairHaar) (s:=rawCylinder W) p
  have a : 0 ≤ fairHaar.real (rawCylinder W) := ENNReal.toReal_nonneg
  unfold High at h
  linarith

end LeastPred
