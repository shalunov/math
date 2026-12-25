module
public import IU1183MixFace
public import IU1183MassPath
@[expose] public section
open MeasureTheory Set Function Filter Topology
open scoped ENNReal symmDiff
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
open EventMeasureAlgebra
set_option maxHeartbeats 800000
variable {X J : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
open scoped Classical
namespace Vote
variable {I : Type*} {s : Finset I} {w : I → ℝ}
variable (C : ℝ → Set X) (f : I → LabelFn X J)

/-- A finite-support sum keeps the vote independent of the face chosen. -/
def score (w : I → ℝ) (x : X) (j : J) :=
  ∑ᶠ i, if (f i).val x = j then w i else (0 : ℝ)

theorem score_eq (hw : w ∈ MixFace s) (x : X) (j : J) :
    score f w x j = ∑ i ∈ s, if (f i).val x = j then w i else 0 := by
  apply finsum_eq_sum_of_support_subset
  intro i hi
  by_contra h
  exact hi (by simp only [hw.2.1 i h,ite_self])

def voters (s : Finset I) (x : X) (j : J) : Finset I :=
  s.filter fun i => (f i).val x = j

theorem score_sum (hw : w ∈ MixFace s) (x : X) (j : J) :
    score f w x j = ∑ i ∈ voters f s x j, w i := by
  rw [score_eq f hw,voters,Finset.sum_filter]

def accepts (w : I → ℝ) (x : X) (j : J) : Prop := x ∈ C (score f w x j)

def select (d : J) (P : J → Prop) : J := if h : ∃ j, P j then h.choose else d

variable {C f}
theorem gt_half (h0 : ∀ r, r ≤ 1/2 → C r = ∅)
    {x : X} {j : J} (h : accepts C f w x j) : 1/2 < score f w x j := by
  by_contra! he
  unfold accepts at h
  rw [h0 _ he] at h
  exact h

theorem unique (h0 : ∀ r, r ≤ 1/2 → C r = ∅) (hw : w ∈ MixFace s)
    {x : X} {j k : J} (hj : accepts C f w x j) (hk : accepts C f w x k) : j = k := by
  by_contra ne
  have h : score f w x j + score f w x k ≤ 1 := by
    rw [score_eq f hw,score_eq f hw,← Finset.sum_add_distrib,← hw.2.2]
    apply Finset.sum_le_sum
    intro i _
    by_cases h : (f i).val x = j
    · rw [ite_eq_left h,ite_eq_right (h.symm ▸ ne : (f i).val x ≠ k),add_zero]
    · rw [ite_eq_right h,zero_add]
      split
      · exact le_rfl
      · exact hw.1 i
  linarith only [h,gt_half h0 hj,gt_half h0 hk]

theorem select_eq (d : J) (h0 : ∀ r, r ≤ 1/2 → C r = ∅) (hw : w ∈ MixFace s)
    {x : X} {j : J} (h : accepts C f w x j) : select d (accepts C f w x) = j := by
  have ex : ∃ k, accepts C f w x k := ⟨j,h⟩
  rw [select,dite_eq_left ex]
  exact unique h0 hw ex.choose_spec h

#print axioms select_eq
end Vote
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end
