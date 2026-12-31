import Predecessor.Readout

/-! The reader depends on degrees alone. The equivalence compares the
localized proof obligation to both conclusions in the stated order. -/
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

def reader (a x : ActualDegrees) : ActualDegrees :=
  if h : ∃ y, IsLeast (bases a x) y then h.choose else a

theorem reader_exact {a x y : ActualDegrees} (l : IsLeast (bases a x) y) :
    reader a x = y := by
  unfold reader
  split
  · rename_i h
    exact h.choose_spec.unique l
  · rename_i h
    exact (h ⟨_,l⟩).elim

def Printed (A : Tape) :=
  (∀ G, OneGeneric A G → ∀ᵐ R ∂fairHaar, Recovers A G R) ∧
    (∀ᶠ G in residual Tape, ∀ᵐ R ∂fairHaar,
      IsLeast (bases (deg A) (deg (input A G R))) (deg (join (A,G))))

theorem localization_iff (A : Tape) :
    Printed A ↔ ¬∃ G i j k W, OneGeneric A G ∧ High W (failure A G i j k) := by
  constructor
  · rintro ⟨h,_⟩ ⟨G,i,j,k,W,g,t⟩
    have u := (ae_recovers_iff A G).mp (h G g) i j k
    have d : fairHaar.real (rawCylinder W ∩ failure A G i j k) ≤
        fairHaar.real (failure A G i j k) := measureReal_mono inter_subset_right
    rw [Measure.real, Measure.real, u, ENNReal.toReal_zero] at d
    exact (not_lt.mpr (d.trans (mul_nonneg (by norm_num) ENNReal.toReal_nonneg))) t
  intro n
  have p : ∀ G, OneGeneric A G → ∀ᵐ R ∂fairHaar, Recovers A G R := by
    intro G g
    by_contra h
    obtain ⟨i,j,k,W,z⟩ := localize h
    exact n ⟨G,i,j,k,W,g,z⟩
  refine ⟨p,?_⟩
  filter_upwards [generic_residual A] with G g
  exact (simultaneous_least (p G g)).mono fun _ h => h.2

end LeastPred
