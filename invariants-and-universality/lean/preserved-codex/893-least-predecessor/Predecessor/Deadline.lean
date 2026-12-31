import Predecessor.Endpoint
import LeastPredecessor.ReverseUpper

/-! Two increasing unions. First fix a common length for the small
event, then a common deadline. No deadline is selected before the length. -/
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

open LeastPredecessor.Upper
open Filter (frequently_atTop)
variable {b w l a : ℕ} {W : Word}
set_option maxHeartbeats 2000000


theorem cell_of_word (W : Word) : ∃ b, rawCylinder W = cell b W.length := by
  obtain ⟨X,h⟩ := InvariantsUniversality.Chapter8.LocalSelection.rawCylinders_nonempty W
  change tapePrefix X W.length = W at h
  obtain ⟨_,b,_,p⟩ := address_covers X W.length
  refine ⟨b,?_⟩
  have s : rawCylinder W = rawCylinder (tapePrefix X W.length) := congrArg _ h.symm
  rw [s]
  exact Set.ext fun y => (agree_cyl X y W.length).trans
    ⟨fun u => u.trans p, fun v => Agree.trans v p.symm⟩

def small (A G : Tape) (i j k b w l a : ℕ) :=
  {R | R ∈ cell b w ∧ ∃ V S, Fails A G R i j k V S ∧
    fairHaar (hit (exprAt k) (join (A,V)) a G) < fairTestBudget l}

theorem small_mono (A G : Tape) (i j k b w l : ℕ) : Monotone (small A G i j k b w l) := by
  rintro r s u R ⟨t,V,S,f,v⟩
  exact ⟨t,V,S,f,lt_of_le_of_lt (measure_mono (hit_anti _ _ _ u)) v⟩

theorem small_union (A G : Tape) (i j k b w l : ℕ) :
    (⋃ a, small A G i j k b w l a) = cell b w ∩ failure A G i j k := by
  ext R
  rw [mem_iUnion]
  constructor
  · rintro ⟨_,p,V,S,f,_⟩
    exact ⟨p,V,S,f⟩
  rintro ⟨p,V,S,f⟩
  have q : 0 < fairTestBudget l := by
    exact pos_iff_ne_zero.mpr (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by finiteness)))
  obtain ⟨a,t⟩ := ((mass_vanishes (exprAt k) f.2.2.2.2).eventually (gt_mem_nhds q)).exists
  exact ⟨a,p,V,S,f,t⟩

theorem deadline (l : ℕ) (p : High W (failure A G i j k)) (u : rawCylinder W = cell b w) :
    ∃ a h, 9 * fairHaar.real (cell b w) <
      10 * fairHaar.real (good (exprAt k) (exprAt i) (exprAt j) A G b w l a h) := by
  unfold High at p
  rw [u] at p
  have z : 0 ≤ fairHaar.real (cell b w) := ENNReal.toReal_nonneg
  have v : 97 * fairHaar.real (cell b w) <
      100 * fairHaar.real (⋃ a, small A G i j k b w l a) := by
    rw [small_union]
    linarith
  obtain ⟨a,ha⟩ := (((tendsto_const_nhds (x:=(100:ℝ))).mul
    (increase_real (small_mono A G i j k b w l))).eventually (lt_mem_nhds v)).exists
  let D := fun h => good (exprAt k) (exprAt i) (exprAt j) A G b w l a h
  have m : Monotone D := by
    rintro r s t R ⟨y,V,S,h,g,c,u⟩
    exact ⟨y,V,S,h,g,c.grow t,u⟩
  have sub : small A G i j k b w l a ⊆ ⋃ h, D h := by
    rintro R ⟨y,V,S,f,q⟩
    have r : computes (exprAt k) (input A V S) G := f.2.2.1
    obtain ⟨h,t⟩ := r.prefix a
    exact mem_iUnion.mpr ⟨h,y,V,S,f.1,f.2.1,t,q⟩
  change 97 * fairHaar.real (cell b w) < 100 * fairHaar.real (small A G i j k b w l a) at ha
  have bnd : 95 * fairHaar.real (cell b w) < 100 * fairHaar.real (⋃ h, D h) := by
    linarith [measureReal_mono (μ:=fairHaar) sub]
  obtain ⟨h,t⟩ := (((tendsto_const_nhds (x:=(100:ℝ))).mul (increase_real m)).eventually
    (lt_mem_nhds bnd)).exists
  change 95 * fairHaar.real (cell b w) < 100 * fairHaar.real (D h) at t
  exact ⟨a,h,show 9 * fairHaar.real (cell b w) < 10 * fairHaar.real (D h) by linarith⟩

end LeastPred
