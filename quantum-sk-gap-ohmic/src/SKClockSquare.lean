module
public import SKPhysicalLaw

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ : ℝ}

def clock : Measure ℝ := volume.restrict (Ioc 0 1)
instance clock_prob : IsProbabilityMeasure clock := by
  constructor
  simp [clock,Real.volume_Ioc]
abbrev clock2 := clock.prod clock
abbrev Kern := Lp ℝ 2 clock2

theorem joint_tape (x : Cube n) (k : ℕ) :
    Measurable (fun y : Tape n k × ℝ => pathAt y.2 x k y.1) := by
  induction k generalizing x with
  | zero => exact measurable_const
  | succ k ih =>
    have a : Measurable (fun y : Fin n × (Tape n k × ℝ) =>
        pathAt y.2.2 (flip y.1 x) k y.2.1) :=
      measurable_from_prod_countable_right fun i => ih (flip i x)
    change Measurable (fun y : (Fin n × ℝ × Tape n k) × ℝ =>
      if y.2 < y.1.2.1 then x else pathAt y.2 (flip y.1.1 x) k y.1.2.2)
    exact Measurable.ite (measurableSet_lt measurable_snd measurable_fst.snd.fst)
      measurable_const (a.comp (measurable_fst.fst.prodMk
        (measurable_fst.snd.snd.prodMk measurable_snd)))

theorem time_path (p : History n) (β : ℝ) :
    Measurable (fun u => spinPath p (β*u)) :=
  (joint_tape p.start p.count).comp (measurable_const.prodMk (measurable_const.mul measurable_id))

def crossQ (β : ℝ) (p r : History n) (y : ℝ × ℝ) :=
  overlap (spinPath p (β*y.1)) (spinPath r (β*y.2))

theorem cross_meas (β : ℝ) (p r : History n) : Measurable (crossQ β p r) :=
  (measurable_of_finite (fun z : Cube n × Cube n => overlap z.1 z.2)).comp
    (((time_path p β).comp measurable_fst).prodMk ((time_path r β).comp measurable_snd))

theorem cross_cap (β : ℝ) (p r : History n) (y : ℝ × ℝ) : |crossQ β p r y| ≤ 1 := by
  by_cases hn : 0 < n
  · exact overlap_le hn _ _
  obtain rfl : n = 0 := by omega
  simp [crossQ,overlap]

theorem cross_mem (β : ℝ) (p r : History n) : MemLp (crossQ β p r) 2 clock2 :=
  MemLp.of_bound (cross_meas β p r).aestronglyMeasurable 1
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs];exact cross_cap ..)

def Rblock (β : ℝ) (p r : History n) : Kern := (cross_mem β p r).toLp _
def Qblock (β : ℝ) (p : History n) : Kern := Rblock β p p

theorem cross_norm (β : ℝ) (p r : History n) :
    ‖Rblock β p r‖^2 = ∫ y, crossQ β p r y ^ 2 ∂clock2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(cross_mem β p r).coeFn_toLp] with y hy
  simp only [Rblock,hy,Real.inner_apply,sq]

theorem cross_unit (β : ℝ) (p r : History n) : ‖Rblock β p r‖ ≤ 1 := by
  have a : (∫ y, crossQ β p r y ^ 2 ∂clock2) ≤ 1 := by
    have i := (cross_mem β p r).integrable_mul (cross_mem β p r)
    simp only [sq]
    exact (integral_mono i (integrable_const (1:ℝ)) (fun y => by
      change crossQ β p r y * crossQ β p r y ≤ 1
      nlinarith [(abs_le.mp (cross_cap β p r y)).1,(abs_le.mp (cross_cap β p r y)).2])).trans_eq
      (by simp)
  rw [← cross_norm] at a
  nlinarith

-- REPORTS
end SK
end
end
#check SK.joint_tape
#print axioms SK.joint_tape
#check SK.time_path
#print axioms SK.time_path
#check SK.cross_meas
#print axioms SK.cross_meas
#check SK.cross_cap
#print axioms SK.cross_cap
#check SK.cross_mem
#print axioms SK.cross_mem
#check SK.cross_norm
#print axioms SK.cross_norm
#check SK.cross_unit
#print axioms SK.cross_unit
