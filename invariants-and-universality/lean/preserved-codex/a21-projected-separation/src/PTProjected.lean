import PTTrack
import PTBudget

/-! Depth-two complete-occurrence prewords with history-and-row labels.
The guards refer to independent crops of the physical decorated names. -/
noncomputable section
namespace ToralAbC.Symbolic.DepthTwo
open Rule Spacer Replacement Feldman Finset DepthOne
open scoped Classical

variable (e : Tolerances) (w v : Word Bits 2) (j k : Row e 2) {o T p U m : ℕ}

theorem projected_cost (hn : (w,j) ≠ (v,k))
    (M : Match (traceList e w j o T) (traceList e v k p U) m) :
    let x := (traceList e w j o T).length
    let y := (traceList e v k p U).length
    512*m ≤ 67*(x+y) + 128*reps e + 9*cellLen e +
      512*cellLen e*(x/turn e + y/turn e + 3) := by
  intro x y
  let X := track (start e w j o) M.left
  let Y := track (start e v k p) M.right
  have hd : 0 < slabs e := lt_of_lt_of_le (by decide) (min_slabs e)
  rw [turn_eq]
  exact total_mass X Y (reps_pos e) (shape 1).scale_pos hd (distinguish e w v j k hn)
    (signal_cells e w j) (signal_cells e v k) (fine_pos e) (fun i => (match_read e w v j k M i).2)

theorem projected_match (hn : (w,j) ≠ (v,k))
    (h : o + T ≤ (angle e 2).q) (h' : p + U ≤ (angle e 2).q)
    (hT : (angle e 2).q ≤ T * 16) (hU : (angle e 2).q ≤ U * 16)
    (M : Match (projected e 1 (fun h i => (h,i)) w j o T)
      (projected e 1 (fun h i => (h,i)) v k p U) m) :
    6*m ≤ (projected e 1 (fun h i => (h,i)) w j o T).length +
      (projected e 1 (fun h i => (h,i)) v k p U).length :=
  one_sixth (Nat.le_mul_of_pos_right (reps e) (fine_pos e)) (turn_min e)
    (length_guards e w v j k h h' hT hU).2 (projected_cost e w v j k hn M)

theorem projected_separation (hn : (w,j) ≠ (v,k))
    (h : o + T ≤ (name e true 2 w j).length) (h' : p + U ≤ (name e true 2 v k).length)
    (hT : (angle e 2).q ≤ T * 16) (hU : (angle e 2).q ≤ U * 16) :
    0 < (projected e 1 (fun h i => (h,i)) w j o T).length ∧
    0 < (projected e 1 (fun h i => (h,i)) v k p U).length ∧
    (2/3 : ℝ) ≤ fbar (projected e 1 (fun h i => (h,i)) w j o T)
      (projected e 1 (fun h i => (h,i)) v k p U) := by
  rw [name_length, real_length] at h h'
  have hx := kept_pos e w j h hT
  have hy := kept_pos e v k h' hU
  refine ⟨hx,hy,?_⟩
  obtain ⟨M⟩ := attained (traceList e w j o T) (traceList e v k p U)
  have hm := projected_match e w v j k hn h h' hT hU M
  change (2/3 : ℝ) ≤ fbar (traceList e w j o T) (traceList e v k p U)
  rw [fbar_eq (Nat.add_pos_left hx _)]
  exact two_thirds (Nat.add_pos_left hx _) hm
end ToralAbC.Symbolic.DepthTwo
