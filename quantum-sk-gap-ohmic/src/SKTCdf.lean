module
public import SKTTimeIndex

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


theorem direction_limit (p : 0 ≤ t) (u : ↥Band) :
    Tendsto (fun k => directionCell k (clockIndex k t) u) atTop
      (𝓝 (if u.val ≤ t then 1 else 0)) := by
  have v (k : ℕ) : t < level k (clockIndex k t+1) ∧
      level k (clockIndex k t+1) ≤ t+1/((k:ℝ)+1) := by
    have m : 0 < (k:ℝ)+1 := by positivity
    rw [level,lt_div_iff₀ m,div_le_iff₀ m,add_mul,one_div,inv_mul_cancel₀ m.ne']
    push_cast
    exact ⟨Nat.lt_floor_add_one _,add_le_add_left (Nat.floor_le (mul_nonneg p m.le)) _⟩
  split_ifs with a
  · exact tendsto_const_nhds.congr' (Eventually.of_forall fun k =>
      (if_pos (a.trans_lt (v k).1)).symm)
  have y : Tendsto (fun k : ℕ => t + 1 / ((k:ℝ)+1)) atTop (𝓝 t) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add t
  apply tendsto_const_nhds.congr'
  filter_upwards [y.eventually (gt_mem_nhds (lt_of_not_ge a))] with k e
  exact (if_neg (not_lt.mpr ((v k).2.trans e.le))).symm

theorem cdf_limit [IsProbabilityMeasure α] (p : 0 ≤ t) :
    Tendsto (fun k => slabMass α k (clockIndex k t)) atTop (𝓝 (lawMass α t)) := by
  have m : MeasurableSet {u : ↥Band | u.val ≤ t} :=
    measurableSet_le measurable_subtype_coe measurable_const
  have e : (∫ u : ↥Band, (if u.val ≤ t then (1:ℝ) else 0) ∂α) = lawMass α t := by
    rw [show (fun u : ↥Band => if u.val ≤ t then (1:ℝ) else 0) =
        {u : ↥Band | u.val ≤ t}.indicator (fun _ => (1:ℝ)) by ext; simp [Set.indicator]]
    rw [integral_indicator m,setIntegral_const,smul_eq_mul,mul_one];rfl
  rw [← e]
  simp_rw [← (direction_integral (α:=α) _ _).2]
  exact tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun k => (direction_integral k _).1.aestronglyMeasurable) (integrable_const _)
    (fun _ => Eventually.of_forall fun _ => by unfold directionCell;split_ifs <;> simp)
    (Eventually.of_forall (direction_limit p))

-- REPORTS
end SK
end
end
#check SK.direction_limit
#print axioms SK.direction_limit
#check SK.cdf_limit
#print axioms SK.cdf_limit
