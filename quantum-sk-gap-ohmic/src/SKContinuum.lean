module
public import SKHistory

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator
namespace SK

variable {n : ℕ}
open Matrix
variable (d : Cube n → ℝ) {Γ β : ℝ}

noncomputable def lastClock (s : ℝ) : Plan n → ℝ
  | [] => s
  | (t,_)::m => lastClock t m

noncomputable def chain (Γ s : ℝ) : Plan n → Mat (Cube n)
  | [] => 1
  | (t,a)::m => energyExp (ham d Γ) (-((t-s : ℝ) : ℂ)) * diagonal a * chain Γ t m

theorem chain_order (Γ β s : ℝ) (m : Plan n) :
    markedM d Γ β s m = chain d Γ s m *
      energyExp (ham d Γ) (-((β-lastClock s m : ℝ) : ℂ)) := by
  induction m generalizing s with
  | nil => rw [markedM,chain,one_mul,lastClock,propM_energy]
  | cons a m ih =>
    rw [markedM,chain,lastClock,propM_energy,ih]
    simp only [Matrix.mul_assoc]

theorem obs_int (m : Plan n) (μ : Measure (History n)) [IsFiniteMeasure μ] :
    Integrable (fun p => observe (spinPath p) m) μ := by
  obtain ⟨B,_,h⟩ := obs_bound m
  exact (integrable_const B).mono' ((obs_meas m).comp spin_meas).aestronglyMeasurable
    (Eventually.of_forall fun _ => h _)

variable (hg : 0 ≤ Γ) (hb : 0 ≤ β)
include hg hb

theorem loop_finite : IsFiniteMeasure (loopMass d Γ β) := by
  have hh : ∀ x, IsFiniteMeasure (fromStart d Γ β x) := start_finite d hg hb
  rw [loopMass,Measure.sum_fintype]
  infer_instance

theorem abs_series (x : Cube n) (m : Plan n) :
    Summable (fun k => ∫ p, ‖observe (spinPath p) m‖ ∂batch d Γ β x k) := by
  have := start_finite d hg hb x
  exact (obs_int m (fromStart d Γ β x)).summable_integral

theorem start_mark (x : Cube n) {m : Plan n} (h : ordered β 0 m) :
    (∫ p, observe (spinPath p) m ∂fromStart d Γ β x) = markedM d Γ β 0 m x x := by
  have := start_finite d hg hb x
  have hi := obs_int m (fromStart d Γ β x)
  have hm := (hasSum_integral_measure (μ := batch d Γ β x) hi).tendsto_sum_nat
  simp_rw [batch_mark d hg β x] at hm
  exact tendsto_nhds_unique hm (marked_series d Γ β le_rfl x x h)

theorem continuum_trace {m : Plan n} (h : ordered β 0 m) :
    (∫ p, observe (spinPath p) m ∂loopMass d Γ β) = trace (markedM d Γ β 0 m) := by
  have hh : ∀ x, IsFiniteMeasure (fromStart d Γ β x) := start_finite d hg hb
  rw [loopMass,Measure.sum_fintype,integral_finsetSum_measure
    (fun x _ => obs_int m (fromStart d Γ β x))]
  exact sum_congr rfl (fun x _ => start_mark d hg hb x h)

theorem partition_mass : (loopMass d Γ β) univ =
    ENNReal.ofReal (partition (basis d Γ) β) := by
  have := loop_finite d hg hb
  have e := continuum_trace d hg hb (m := []) hb
  rw [show (fun p : History n => observe (spinPath p) []) = fun _ => (1:ℂ) from rfl,
    integral_const,Complex.real_smul,mul_one,markedM,propM_energy,sub_zero,
    Z_trace (basis d Γ)] at e
  rw [← Complex.ofReal_injective e,ofReal_measureReal]

theorem gibbs_probability : IsProbabilityMeasure (gibbsLoops d Γ β) := by
  have hp := partition_pos (basis d Γ) β
  constructor
  rw [gibbsLoops,Measure.smul_apply,smul_eq_mul,partition_mass d hg hb,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hp.le),inv_mul_cancel₀ hp.ne',ENNReal.ofReal_one]

theorem ordered_trace {m : Plan n} (h : ordered β 0 m) :
    (∫ p, observe (spinPath p) m ∂gibbsLoops d Γ β) =
      trace (markedM d Γ β 0 m) / partition (basis d Γ) β := by
  rw [gibbsLoops,integral_smul_measure,continuum_trace d hg hb h,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (partition_pos _ _).le),
    Complex.real_smul,Complex.ofReal_inv,div_eq_inv_mul]

/-- R102 (3.27). The head is at zero. The remaining diagonal marks can be any
complex functions on the cube, and all clock comparisons are non-strict. -/
theorem microscopic_path (a : Cube n → ℂ) {m : Plan n} (h : ordered β 0 m) :
    (∫ p, a (spinPath p 0) * observe (spinPath p) m ∂gibbsLoops d Γ β) =
      trace (energyExp (ham d Γ) (-((β-lastClock 0 m : ℝ) : ℂ)) *
        diagonal a * chain d Γ 0 m) / partition (basis d Γ) β := by
  have e := ordered_trace d hg hb (m := (0,a)::m) ⟨le_rfl,h⟩
  rw [markedM,propM_same,one_mul,chain_order,← Matrix.mul_assoc,trace_mul_comm,
    ← Matrix.mul_assoc] at e
  exact e

-- REPORTS
end SK
end
end
#check SK.chain_order
#print axioms SK.chain_order
#check SK.obs_int
#print axioms SK.obs_int
#check SK.loop_finite
#print axioms SK.loop_finite
#check SK.abs_series
#print axioms SK.abs_series
#check SK.start_mark
#print axioms SK.start_mark
#check SK.continuum_trace
#print axioms SK.continuum_trace
#check SK.partition_mass
#print axioms SK.partition_mass
#check SK.gibbs_probability
#print axioms SK.gibbs_probability
#check SK.ordered_trace
#print axioms SK.ordered_trace
#check SK.microscopic_path
#print axioms SK.microscopic_path
