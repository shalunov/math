module
public import SKContinuum

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator
namespace SK

variable {n : ℕ}
variable (d : Cube n → ℝ) (Γ β : ℝ)

def densityH (p : History n) := closedWeight d Γ β p.start p.count p.tape

theorem densityH_meas : Measurable (densityH d Γ β) :=
  histories fun x k => closed_meas d Γ β x k

theorem miss_meas (a : ℝ) (k : ℕ) : MeasurableSet {w : Tape n k | misses a k w} := by
  induction k with
  | zero => exact MeasurableSet.univ
  | succ k ih =>
    exact ((measurableSet_eq_fun (show Measurable (fun z : Fin n × ℝ × Tape n k => z.2.1) from measurable_snd.fst) (measurable_const (a := a))).compl).inter
      (measurable_snd.snd ih)

theorem record_ae {P : History n → Prop} (h : MeasurableSet {p | P p})
    (e : ∀ x k, ∀ᵐ w ∂baseTape n β k, closedWeight d Γ β x k w ≠ 0 → P (record x k w)) :
    ∀ᵐ p ∂gibbsLoops d Γ β, P p := by
  apply Measure.ae_smul_measure
  apply Measure.ae_sum_iff.mpr
  intro x
  apply Measure.ae_sum_iff.mpr
  intro k
  exact (ae_map_iff (measurable_record x k).aemeasurable h).mpr
    ((ae_withDensity_iff (closed_meas d Γ β x k)).mpr (e x k))

theorem jump_null (a : ℝ) : ∀ᵐ p ∂gibbsLoops d Γ β, misses a p.count p.tape := by
  apply record_ae
  · exact MeasurableSpace.measurableSet_iInf.mpr fun x =>
      MeasurableSpace.measurableSet_iInf.mpr fun k => miss_meas a k
  · intro x k
    filter_upwards [misses_ae n k β a] with w hw
    exact fun _ => hw

theorem fixed_marks_null (m : Plan n) :
    ∀ᵐ p ∂gibbsLoops d Γ β, ∀ a ∈ m, misses a.1 p.count p.tape := by
  induction m with
  | nil => simp
  | cons a m ih =>
    filter_upwards [jump_null d Γ β a.1,ih] with p hp h
    intro b hb
    rcases List.mem_cons.mp hb with e | e
    · exact e.symm ▸ hp
    · exact h b e

theorem closed_history :
    ∀ᵐ p ∂gibbsLoops d Γ β,
      valid β 0 p.count p.tape ∧ finish p.start p.count p.tape = p.start ∧
      spinPath p 0 = p.start ∧ spinPath p β = p.start ∧
      densityH d Γ β p = ENNReal.ofReal (Γ^p.count *
        Real.exp (-(∫ t in 0..β, d (spinPath p t)))) := by
  have a : ∀ᵐ p ∂gibbsLoops d Γ β, densityH d Γ β p ≠ 0 :=
    record_ae d Γ β (measurableSet_eq_fun (densityH_meas d Γ β) measurable_const).compl
      (fun _ _ => Eventually.of_forall fun _ h => h)
  filter_upwards [a] with p hp
  rcases p with ⟨x,k,w⟩
  change closedWeight d Γ β x k w ≠ 0 at hp
  have h : valid β 0 k w := by
    by_contra bad
    simp [closedWeight,density_support x bad] at hp
  have e : finish x k w = x := by
    by_contra bad
    simp [closedWeight,bad] at hp
  refine ⟨h,e,path_initial h le_rfl x,(path_final h le_rfl x).trans e,?_⟩
  simp only [densityH,closedWeight,if_pos e,density_formula x h,spinPath,trajectory]

-- REPORTS
end SK
end
end
#check SK.densityH_meas
#print axioms SK.densityH_meas
#check SK.miss_meas
#print axioms SK.miss_meas
#check SK.record_ae
#print axioms SK.record_ae
#check SK.jump_null
#print axioms SK.jump_null
#check SK.fixed_marks_null
#print axioms SK.fixed_marks_null
#check SK.closed_history
#print axioms SK.closed_history
