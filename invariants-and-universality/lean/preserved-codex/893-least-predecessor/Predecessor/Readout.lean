import Predecessor.Meeting
import Predecessor.Samples
import Predecessor.Degrees

/-! The same sample and actual pair of outputs witness infinitely many
committed certificates. Only the first selected open at a target contributes. -/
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
open InvariantsUniversality.Chapter8.ClassHitTests (rawCylinder_at)

variable {W : Word} {ok : ℕ → ℕ → Prop} {U : ℕ → ℕ → Set Tape}
  {T : ℕ → ℕ → Set Tape}

def committed (ok : ℕ → ℕ → Prop) (U : ℕ → ℕ → Set Tape) (n : ℕ) :=
  ⋃ j, ⋃ (_ : ok n j), U n j

/-- The target word may vary with both the level and the queried prefix.
In particular this does not require that any preselected success contains G. -/
theorem meet_searches (g : OneGeneric A G)
    (op : ∀ n, EffectiveOpen A (committed ok U n))
    (near : ∀ n τ, G ∈ rawCylinder τ →
       ∃ j, ok n j ∧ (U n j).Nonempty ∧ U n j ⊆ rawCylinder τ) :
    ∀ n, ∃ j, ok n j ∧ G ∈ U n j := by
  intro n
  apply meet_committed g (op n)
  intro l
  have p := near n (tapePrefix G l) (by simp [rawCylinder])
  rwa [rawCylinder_at] at p

theorem readout (g : OneGeneric A G) (h : High W (failure A G i j k))
    (op : ∀ n, EffectiveOpen A (committed ok U n))
    (near : ∀ n τ, G ∈ rawCylinder τ →
       ∃ q, ok n q ∧ (U n q).Nonempty ∧ U n q ⊆ rawCylinder τ)
    (mass : ∀ n q, ok n q → Large W (T n q)) :
    ∃ R V S, Fails A G R i j k V S ∧
      ∃ᶠ n in atTop, ∃ q, ok n q ∧ G ∈ U n q ∧ R ∈ T n q := by
  choose a p l using meet_searches g op near
  obtain ⟨R,⟨V,S,z⟩,t⟩ := limsup_hits (measurable_failure _ _ _ _ _) h
    (fun n => mass n (a n) (p n))
  refine ⟨R,V,S,z,frequently_atTop.mpr fun n => ?_⟩
  obtain ⟨m,v,y⟩ := frequently_atTop.mp t n
  exact ⟨m,v,a m,p m,l m,y⟩

/-- Failure of either printed assertion, for a given relative generic,
provides a single triple of programs and one localized sample cylinder. -/
theorem localized_counterexample (h : ¬∀ᵐ R ∂fairHaar, Recovers A G R ∧
    IsLeast (bases (deg A) (deg (input A G R))) (deg (join (A,G)))) :
    ∃ i j k W, High W (failure A G i j k) :=
  localize fun p => h (simultaneous_least p)

end LeastPred
