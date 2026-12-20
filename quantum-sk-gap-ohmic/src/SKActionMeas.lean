module
public import SKAction

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ : ℝ}

theorem quad_tape (x : Cube n) (k : ℕ) (β : ℝ) :
    Measurable (fun y : Tape n k × (ℝ × ℝ) =>
      crossQ β (record x k y.1) (record x k y.1) y.2) :=
  (measurable_of_finite (fun z : Cube n × Cube n => overlap z.1 z.2)).comp
    (((joint_tape x k).comp (measurable_fst.prodMk (measurable_const.mul measurable_snd.fst))).prodMk
      ((joint_tape x k).comp (measurable_fst.prodMk (measurable_const.mul measurable_snd.snd))))

theorem quad_meas (n : ℕ) (β : ℝ) : Measurable (fun p : History n => ‖Qblock β p‖^2) := by
  apply histories
  intro x k
  simp_rw [Qblock,cross_norm]
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  exact ((quad_tape x k β).pow_const 2).stronglyMeasurable

theorem test_repr (β : ℝ) (D : Kern) (p : History n) :
    inner ℝ D (Qblock β p) = ∫ y, D y * crossQ β p p y ∂clock2 := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(cross_mem β p p).coeFn_toLp] with y hy
  simp only [Qblock,Rblock,hy,Real.inner_apply,mul_comm]

theorem test_meas (n : ℕ) (β : ℝ) (D : Kern) :
    Measurable (fun p : History n => inner ℝ D (Qblock β p)) := by
  apply histories
  intro x k
  simp_rw [test_repr]
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  exact (((Lp.stronglyMeasurable D).measurable.comp measurable_snd).mul
    (quad_tape x k β)).stronglyMeasurable

theorem coeff_meas (β : ℝ) (e : Bond n) :
    Measurable (fun p : History n => clockCoeff β p e) := by
  apply histories
  intro x k
  apply StronglyMeasurable.measurable
  unfold clockCoeff
  apply StronglyMeasurable.integral_prod_right
  exact ((measurable_of_finite (fun x : Cube n => fieldCoeff β x e)).comp
    ((joint_tape x k).comp
      (measurable_fst.prodMk (measurable_const.mul measurable_snd)))).stronglyMeasurable

theorem G_meas (β : ℝ) (g : Sample n) : Measurable (Gaction β g) :=
  Finset.measurable_fun_sum _ fun i _ => (coeff_meas β i).mul measurable_const

theorem G_joint (β : ℝ) (n : ℕ) :
    Measurable (fun x : Sample n × History n => Gaction β x.1 x.2) :=
  Finset.measurable_fun_sum _ fun i _ =>
    ((coeff_meas β i).comp measurable_snd).mul ((measurable_pi_apply _).comp measurable_fst)

theorem G_bound (hb : 0 < β) (g : Sample n) (p : History n) :
    |Gaction β g p| ≤ β * sizeD (energy g) := by
  rw [action_clock hb,abs_neg,← Real.norm_eq_abs]
  have a := intervalIntegral.norm_integral_le_of_norm_le
    (f := fun t => energy g (spinPath p t)) (g := fun _ => sizeD (energy g))
    (μ := volume) hb.le (Eventually.of_forall fun t _ => by
      rw [Real.norm_eq_abs]
      exact single_le_sum (f := fun z => |energy g z|) (fun _ _ => abs_nonneg _) (mem_univ _))
        intervalIntegrable_const
  simpa using a

-- REPORTS
end SK
end
end
#check SK.quad_tape
#print axioms SK.quad_tape
#check SK.quad_meas
#print axioms SK.quad_meas
#check SK.test_repr
#print axioms SK.test_repr
#check SK.test_meas
#print axioms SK.test_meas
#check SK.coeff_meas
#print axioms SK.coeff_meas
#check SK.G_meas
#print axioms SK.G_meas
#check SK.G_joint
#print axioms SK.G_joint
#check SK.G_bound
#print axioms SK.G_bound
