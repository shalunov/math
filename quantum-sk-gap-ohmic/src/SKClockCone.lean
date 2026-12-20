module
public import SKPairClosure

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

open SKPressureContact
variable {Γ β : ℝ} {F : Kern → ℝ} {K D : Kern}

abbrev ClockVector := Lp ℝ 2 clock
def separableTest (u v : ClockVector) (y : ℝ × ℝ) := u y.1 * v y.2

theorem separated_mem (u v : ClockVector) : MemLp (separableTest u v) 2 clock2 := by
  have m : Measurable (separableTest u v) := ((Lp.stronglyMeasurable u).measurable.comp
    measurable_fst).mul ((Lp.stronglyMeasurable v).measurable.comp measurable_snd)
  apply (memLp_two_iff_integrable_sq m.aestronglyMeasurable).mpr
  simp only [separableTest,mul_pow]
  exact ((memLp_two_iff_integrable_sq (Lp.memLp u).aestronglyMeasurable).mp (Lp.memLp u)).mul_prod
    ((memLp_two_iff_integrable_sq (Lp.memLp v).aestronglyMeasurable).mp (Lp.memLp v))

def clockRank (u v : ClockVector) : Kern := (separated_mem u v).toLp _

def positiveClock (D : Kern) :=
  (∀ u v : ClockVector, inner ℝ (clockRank u v) D = inner ℝ (clockRank v u) D) ∧
  ∀ u : ClockVector, 0 ≤ inner ℝ (clockRank u u) D

variable {n : ℕ}
def oneLeg (β : ℝ) (p : History n) (i : Fin n) (u : ClockVector) (t : ℝ) :=
  u t * spin p i (β*t)

theorem one_leg_int (β : ℝ) (p : History n) (i : Fin n) (u : ClockVector) :
    Integrable (oneLeg β p i u) clock := by
  have v : MemLp (fun t => spin p i (β*t)) 2 clock :=
    MemLp.of_bound ((measurable_of_finite (fun x : Cube n => s x i)).comp
      (time_path p β)).aestronglyMeasurable 1 (Eventually.of_forall fun t => by
        change ‖spin p i (β*t)‖ ≤ _
        rw [Real.norm_eq_abs,abs_spin])
  exact (Lp.memLp u).integrable_mul v

theorem rank_block (β : ℝ) (p : History n) (u v : ClockVector) :
    inner ℝ (clockRank u v) (Qblock β p) =
      (∑ i, (∫ t, oneLeg β p i u t ∂clock) * ∫ t, oneLeg β p i v t ∂clock) / n := by
  rw [test_repr]
  simp_rw [← integral_prod_mul (μ:=clock) (ν:=clock) (oneLeg β p _ u) (oneLeg β p _ v)]
  rw [← integral_finsetSum _ (fun i _ => (one_leg_int β p i u).mul_prod (one_leg_int β p i v)),
    ← integral_div]
  apply integral_congr_ae
  filter_upwards [(separated_mem u v).coeFn_toLp] with y hy
  simp only [clockRank,hy,separableTest,crossQ,overlap,oneLeg,spin,← mul_div_assoc,Finset.mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

theorem positive_diagonal (β : ℝ) (p : History n) : positiveClock (Qblock β p) := by
  constructor
  · intro u v
    rw [rank_block,rank_block]
    congr 1
    exact sum_congr rfl fun i _ => mul_comm ..
  · intro u
    rw [rank_block]
    exact div_nonneg (sum_nonneg fun i _ => mul_self_nonneg _) (Nat.cast_nonneg n)

theorem cone_smul {c : ℝ} (hc : 0 ≤ c) (p : positiveClock D) : positiveClock (c • D) := by
  constructor
  · intro u v
    rw [real_inner_smul_right,real_inner_smul_right,p.1]
  · intro u
    rw [real_inner_smul_right]
    exact mul_nonneg hc (p.2 _)

-- REPORTS
end SK
end
end
#check SK.separated_mem
#print axioms SK.separated_mem
#check SK.one_leg_int
#print axioms SK.one_leg_int
#check SK.rank_block
#print axioms SK.rank_block
#check SK.positive_diagonal
#print axioms SK.positive_diagonal
#check SK.cone_smul
#print axioms SK.cone_smul
