module
public import SKTBalance

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l b : ℕ} {Γ β γ p d a s t u v B C : ℝ} {X D : Kern}
variable {α : Measure ↥Band} {w r : ℕ → ℝ} {c : LeafCode m}
variable {I J P : Type} [Fintype I] [Fintype J] [MeasurableSpace P]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}
variable {F G : ℝ → ℝ}
variable {q : ℝ} {z : ↥Band} {hb : 0 < β}


theorem grid_direction (k : ℕ) (u : ↥Band) :
    (∑ i ∈ Finset.range (k+1), directionCell k i u) = ↑(k+1:ℕ) - (meshIndex k u : ℝ) := by
  let m := meshIndex k u
  have h : m ≤ k+1 := mesh_index_cap k u
  rw [show (∑ i ∈ Finset.range (k+1), directionCell k i u) =
      ∑ i ∈ Finset.range (m+(k+1-m)), directionCell k i u by rw [Nat.add_sub_of_le h],
    Finset.sum_range_add, Finset.sum_eq_zero (s:=Finset.range m)
      (fun i hi => show directionCell k i u = 0 from
        if_neg (not_lt.mpr ((mesh_slice k i u).mp (Finset.mem_range.mp hi)))),zero_add]
  rw [Finset.sum_congr rfl (g:=fun _ => (1:ℝ)) (fun i _ =>
    show directionCell k (m+i) u = 1 from if_pos
      (lt_of_not_ge (mt (mesh_slice k _ u).mpr (not_lt.mpr (Nat.le_add_right m i)))))]
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,Nat.cast_sub h]

theorem grid_slope [IsProbabilityMeasure α] (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern)
    {u v : ↥Band} (l : u.val ≤ v.val) (k : ℕ) :
    |meshClock Γ β X α u k - meshClock Γ β X α v k| ≤
      β^2/2 * ((rounded k v).val - (rounded k u).val) := by
  let s := β / Real.sqrt ((k:ℝ)+1)
  rw [clock_weights hg hb,clock_weights hg hb,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  refine le_trans (b:=(∑ i ∈ Finset.range (k+1),
    (directionCell k i u - directionCell k i v)* (s^2/2))) (Finset.sum_le_sum fun i _ => ?_) ?_
  · have a : directionCell k i v ≤ directionCell k i u := by
      unfold directionCell; split_ifs <;> norm_num
      linarith
    have b := weight_unit (α:=α) hg hb X k i
    change |(directionCell k i u - slabMass α k i)*(s^2/2)*meshWeight Γ β X α k i -
      (directionCell k i v - slabMass α k i)*(s^2/2)*meshWeight Γ β X α k i| ≤ _
    rw [← sub_mul,← sub_mul,sub_sub_sub_cancel_right,
      abs_of_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr a) (by positivity)) b.1)]
    exact mul_le_of_le_one_right (mul_nonneg (sub_nonneg.mpr a) (by positivity)) b.2
  rw [← Finset.sum_mul,Finset.sum_sub_distrib,grid_direction,grid_direction]
  unfold s rounded level
  rw [div_pow,Real.sq_sqrt (by positivity)]
  apply le_of_eq
  ring

-- REPORTS
end SK
end
end
#check SK.grid_direction
#print axioms SK.grid_direction
#check SK.grid_slope
#print axioms SK.grid_slope
