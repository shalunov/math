module
public import SKContactCeiling

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ : ℝ}
variable {K D : Kern} {δ ε : ℝ}

theorem exp_bend (x y b : ℝ) (h : |y| ≤ b) (p : b ≤ 1) :
    Real.exp (x+y) + Real.exp (x-y) ≤ 2*(1+b^2)*Real.exp x := by
  have t := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (h.trans p))).2
  have u := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le
    ((abs_neg y).trans_le (h.trans p)))).2
  have q := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at q
  rw [sub_eq_add_neg,Real.exp_add,Real.exp_add,← mul_add,mul_comm (Real.exp x)]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

theorem log_bend {x y z b : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : y+z ≤ 2*(1+b^2)*x) :
    Real.log y + Real.log z ≤ 2*Real.log x + 2*b^2 := by
  have j := Real.log_le_sub_one_of_pos (div_pos hy hx)
  have k := Real.log_le_sub_one_of_pos (div_pos hz hx)
  rw [Real.log_div hy.ne' hx.ne'] at j
  rw [Real.log_div hz.ne' hx.ne'] at k
  have a := (div_le_iff₀ hx).mpr h
  rw [add_div] at a
  linarith

theorem ring_bend (hg : 0 ≤ Γ) (hb : 0 < β) (X Y : Kern) (u : ‖Y‖ ≤ 1) :
    ringFree Γ β (X+Y) + ringFree Γ β (X-Y) ≤ 2*ringFree Γ β X + 2*‖Y‖^2 := by
  have := free_prob hg hb 1
  let μ := freeLoops 1 Γ β
  have a (J : Kern) := expo_pos (μ:=μ) (local_tilt_tame β J 1)
  have b (J : Kern) := tame_int (μ:=μ) (tame_exp (local_tilt_tame β J 1))
  refine log_bend (a _) (a _) (a _) ?_
  rw [expoZ,expoZ,expoZ,← integral_add (b _) (b _),← integral_const_mul]
  apply integral_mono ((b _).add (b _)) ((b _).const_mul _)
  intro p
  simp only [Pi.add_apply,localMark,inner_add_left,inner_sub_left,Nat.cast_one,one_mul]
  exact exp_bend _ _ _ ((abs_real_inner_le_norm ..).trans
    (mul_le_of_le_one_right (norm_nonneg _) (cross_unit ..))) u

theorem tangent_ceiling (hg : 0 ≤ Γ) (hb : 0 < β)
    (d : D ∈ optimizerSet β (physicalF Γ β) 0)
    (l : ringFree Γ β (ringField β 1 D) ≤ physicalF Γ β (ringField β 1 D))
    {Y : Kern} (u : ‖Y-ringField β 1 D‖ ≤ 1) :
    ringFree Γ β Y ≤ physicalF Γ β (ringField β 1 D) + inner ℝ (Y-ringField β 1 D) D +
      2*‖Y-ringField β 1 D‖^2 := by
  let X := ringField β 1 D
  have p := ring_bend hg hb X (Y-X) u
  rw [add_sub_cancel] at p
  have q := base_tangent hg hb d (X-(Y-X))
  change inner ℝ (X-(Y-X)-X) D ≤ _ at q
  rw [show X-(Y-X)-X = -(Y-X) by abel,inner_neg_left] at q
  linarith [contact_ring_upper hg hb (X-(Y-X))]

-- REPORTS
end SK
end
end
#check SK.exp_bend
#print axioms SK.exp_bend
#check SK.log_bend
#print axioms SK.log_bend
#check SK.ring_bend
#print axioms SK.ring_bend
#check SK.tangent_ceiling
#print axioms SK.tangent_ceiling
