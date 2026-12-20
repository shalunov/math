module
public import SKScalarResidual

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ : ℝ}
variable {K D : Kern} {δ ε : ℝ}

theorem static_projector (hb : 0 < β) (u v : ClockVector) :
    inner ℝ (clockRank u v) (probeMark hb 0) =
      (∫ t, u t ∂clock) * (∫ t, v t ∂clock) := by
  rw [L2.inner_def,← integral_prod_mul (μ:=clock) (ν:=clock) (fun t => u t) (fun t => v t)]
  apply integral_congr_ae
  filter_upwards [(separated_mem u v).coeFn_toLp,(osc_mem hb 0).coeFn_toLp] with y e l
  simp only [clockRank,probeMark,Real.inner_apply,e,l,separableTest,oscillator,abs_zero,
    thermal_zero,mul_one]

theorem static_norm (hb : 0 < β) (z : Replicas n) :
    ‖Rblock β z.1 z.2 - staticCoord β z • probeMark hb 0‖^2 = nonstaticSq β z := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (Rblock β z.1 z.2) (staticCoord β z • probeMark hb 0),
    Lp.coeFn_smul (staticCoord β z) (probeMark hb 0),
    (cross_mem β z.1 z.2).coeFn_toLp,(osc_mem hb 0).coeFn_toLp] with y a b c e
  rw [a,Pi.sub_apply,b,Pi.smul_apply]
  simp only [Real.inner_apply,Rblock,c,probeMark,e,
    oscillator,abs_zero,thermal_zero,smul_eq_mul,mul_one,sq,staticCoord]

theorem cross_rank (β : ℝ) (p q : History n) (u v : ClockVector) :
    inner ℝ (clockRank u v) (Rblock β p q) =
      (∑ i, (∫ t, oneLeg β p i u t ∂clock) * ∫ t, oneLeg β q i v t ∂clock) / n := by
  rw [L2.inner_def]
  simp_rw [← integral_prod_mul (μ:=clock) (ν:=clock) (oneLeg β p _ u) (oneLeg β q _ v)]
  rw [← integral_finsetSum _ (fun i _ => (one_leg_int β p i u).mul_prod (one_leg_int β q i v)),
    ← integral_div]
  apply integral_congr_ae
  filter_upwards [(separated_mem u v).coeFn_toLp,(cross_mem β p q).coeFn_toLp] with y hy h
  simp only [Real.inner_apply,clockRank,hy,Rblock,h,separableTest,crossQ,overlap,oneLeg,spin,
    ← mul_div_assoc,Finset.mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

theorem rank_gram (β : ℝ) (p q : History n) (u : ClockVector) :
    2*|inner ℝ (clockRank u u) (Rblock β p q)| ≤
      inner ℝ (clockRank u u) (Qblock β p) + inner ℝ (clockRank u u) (Qblock β q) := by
  rw [cross_rank,rank_block,rank_block,abs_div,Nat.abs_cast,← mul_div_assoc,← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) (by norm_num :
    (0:ℝ) ≤ 2)).trans ?_
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [abs_mul]
  nlinarith [sq_nonneg (|∫ t, oneLeg β p i u t ∂clock| - |∫ t, oneLeg β q i u t ∂clock|),
    sq_abs (∫ t, oneLeg β p i u t ∂clock),sq_abs (∫ t, oneLeg β q i u t ∂clock)]

-- REPORTS
end SK
end
end
#check SK.static_projector
#print axioms SK.static_projector
#check SK.static_norm
#print axioms SK.static_norm
#check SK.cross_rank
#print axioms SK.cross_rank
#check SK.rank_gram
#print axioms SK.rank_gram
