module
public import SKActivityTail

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ}

variable {Γ β : ℝ}
theorem joint_dy (Γ β : ℝ) (x : Cube n) (k : ℕ)
    {A : Type} [MeasurableSpace A] {r : A → ℝ} {z : A → Tape n k} {D : A → Cube n → ℝ}
    (hr : Measurable r) (hz : Measurable z) (hd : Measurable D) :
    Measurable (fun a => dyWeight (D a) Γ β (r a) x k (z a)) := by
  induction k generalizing A x with
  | zero =>
    simp only [dyWeight,stay]
    exact ((hr.sub measurable_const).mul ((measurable_pi_apply x).comp hd)).exp
  | succ k ih =>
    change A → Fin n × ℝ × Tape n k at z
    have hz' : Measurable (fun a => (z a : Fin n × ℝ × Tape n k)) := hz
    have aux : Measurable (fun p : Fin n × A =>
        dyWeight (D p.2) Γ β (r p.2) x (k+1) (p.1,(z p.2).2)) := by
      apply measurable_from_prod_countable_right
      intro i
      simp only [dyWeight,stay]
      exact Measurable.ite ((measurableSet_lt hr hz'.snd.fst).inter
        (measurableSet_lt hz'.snd.fst measurable_const))
        (((((hr.sub hz'.snd.fst).mul ((measurable_pi_apply x).comp hd)).exp).mul
          measurable_const).mul (ih (Micro.flip i x) hz'.snd.fst hz'.snd.snd hd)) measurable_const
    exact aux.comp (hz'.fst.prodMk measurable_id)

theorem joint_batch (Γ β : ℝ) (x : Cube n) (k : ℕ) {s : Set (History n)} (hs : MeasurableSet s) :
    Measurable (fun d => batch d Γ β x k s) := by
  simp only [batch,Measure.map_apply (measurable_record x k) hs,
    withDensity_apply _ ((measurable_record x k) hs)]
  apply Measurable.lintegral_prod_right
  exact (Measurable.ite (measurableSet_eq_fun ((jump_meas x k).comp measurable_snd) measurable_const)
    (joint_dy Γ β x k measurable_const measurable_snd measurable_fst) measurable_const).ennreal_ofReal

theorem joint_mass (Γ β : ℝ) {s : Set (History n)} (hs : MeasurableSet s) :
    Measurable (fun d => loopMass d Γ β s) := by
  simp only [loopMass,fromStart,Measure.sum_apply _ hs]
  exact Measurable.tsum fun x => Measurable.tsum fun k => joint_batch Γ β x k hs

theorem joint_law (hg : 0 ≤ Γ) (hb : 0 ≤ β) :
    Measurable (fun d : Cube n → ℝ => gibbsLoops d Γ β) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp only [gibbsLoops,Measure.smul_apply,smul_eq_mul,
    ENNReal.ofReal_inv_of_pos (partition_pos _ _),←partition_mass _ hg hb]
  exact (joint_mass Γ β MeasurableSet.univ).inv.mul (joint_mass Γ β hs)

theorem energy_meas : Measurable (energy (n := n)) := by
  apply measurable_pi_lambda
  intro x
  unfold energy
  exact measurable_const.mul (Finset.measurable_fun_sum _
    (fun i _ => (measurable_pi_apply i).mul measurable_const))

-- REPORTS
end SK
end
end
#check SK.joint_dy
#print axioms SK.joint_dy
#check SK.joint_batch
#print axioms SK.joint_batch
#check SK.joint_mass
#print axioms SK.joint_mass
#check SK.joint_law
#print axioms SK.joint_law
#check SK.energy_meas
#print axioms SK.energy_meas
