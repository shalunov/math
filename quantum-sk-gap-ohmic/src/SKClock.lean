module
public import SKIncrement

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator
namespace SK

variable {n : ℕ}
/-- A chronological list of exactly k labeled jump times. -/
noncomputable def Tape (n : ℕ) : ℕ → Type
  | 0 => Unit
  | k+1 => Fin n × ℝ × Tape n k

noncomputable instance tapeSpace (n : ℕ) : (k : ℕ) → MeasurableSpace (Tape n k)
  | 0 => inferInstanceAs (MeasurableSpace Unit)
  | k+1 => @MeasurableSpace.prod (Fin n) (ℝ × Tape n k) inferInstance
      (@MeasurableSpace.prod ℝ (Tape n k) inferInstance (tapeSpace n k))

noncomputable def baseTape (n : ℕ) (β : ℝ) : (k : ℕ) → Measure (Tape n k)
  | 0 => Measure.dirac (show Tape n 0 from ())
  | k+1 => (Measure.count (α := Fin n)).prod
      ((volume.restrict (Ioo 0 β)).prod (baseTape n β k))

noncomputable instance finiteTape (n : ℕ) (β : ℝ) : (k : ℕ) → IsFiniteMeasure (baseTape n β k)
  | 0 => by rw [baseTape]; infer_instance
  | k+1 => by
    have htape := finiteTape n β k
    have : IsFiniteMeasure (volume.restrict (Set.Ioo 0 β)) :=
      ⟨by rw [Measure.restrict_apply_univ,Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    rw [baseTape]
    exact Measure.prod.instIsFiniteMeasure _ _

noncomputable def valid (β s : ℝ) : (k : ℕ) → Tape n k → Prop
  | 0, _ => True
  | k+1, w =>
    let z : Fin n × ℝ × Tape n k := w
    s < z.2.1 ∧ z.2.1 < β ∧ valid β z.2.1 k z.2.2

noncomputable def misses (a : ℝ) : (k : ℕ) → Tape n k → Prop
  | 0, _ => True
  | k+1, w =>
    let z : Fin n × ℝ × Tape n k := w
    z.2.1 ≠ a ∧ misses a k z.2.2

noncomputable def finish (x : Cube n) : (k : ℕ) → Tape n k → Cube n
  | 0, _ => x
  | k+1, w =>
    let z : Fin n × ℝ × Tape n k := w
    finish (flip z.1 x) k z.2.2

noncomputable def pathAt (t : ℝ) (x : Cube n) : (k : ℕ) → Tape n k → Cube n
  | 0, _ => x
  | k+1, w =>
    let z : Fin n × ℝ × Tape n k := w
    if t < z.2.1 then x else pathAt t (flip z.1 x) k z.2.2

noncomputable def stay (d : Cube n → ℝ) (s u : ℝ) (x : Cube n) := Real.exp ((s-u)*d x)

noncomputable def dyWeight (d : Cube n → ℝ) (Γ β s : ℝ) (x : Cube n) : (k : ℕ) → Tape n k → ℝ
  | 0, _ => stay d s β x
  | k+1, w =>
    let z : Fin n × ℝ × Tape n k := w
    if s < z.2.1 ∧ z.2.1 < β then
      stay d s z.2.1 x * Γ * dyWeight d Γ β z.2.1 (flip z.1 x) k z.2.2
    else 0

theorem stay_mul (d : Cube n → ℝ) (s t u : ℝ) (x : Cube n) :
    stay d s t x * stay d t u x = stay d s u x := by
  unfold stay
  rw [← Real.exp_add]
  congr 1
  ring

theorem path_initial {β s t : ℝ} {k : ℕ} {w : Tape n k}
    (h : valid β s k w) (ht : t ≤ s) (x : Cube n) : pathAt t x k w = x := by
  cases k with
  | zero => rfl
  | succ k =>
    change Fin n × ℝ × Tape n k at w
    simp only [valid] at h
    simp only [pathAt, if_pos (ht.trans_lt h.1)]

theorem path_final {β s t : ℝ} {k : ℕ} {w : Tape n k}
    (h : valid β s k w) (ht : β ≤ t) (x : Cube n) : pathAt t x k w = finish x k w := by
  induction k generalizing s x with
  | zero => rfl
  | succ k ih =>
    change Fin n × ℝ × Tape n k at w
    simp only [valid] at h
    simp only [pathAt,finish,if_neg (not_lt.mpr (h.2.1.le.trans ht))]
    exact ih h.2.2 _

theorem jump_meas (x : Cube n) (k : ℕ) : Measurable (finish x k) := by
  induction k generalizing x with
  | zero => exact measurable_const
  | succ k ih =>
    apply measurable_from_prod_countable_right (α := Fin n) (β := ℝ × Tape n k)
    intro i
    exact (ih (flip i x)).comp measurable_snd

theorem path_meas (t : ℝ) (x : Cube n) (k : ℕ) : Measurable (pathAt t x k) := by
  induction k generalizing x with
  | zero => exact measurable_const
  | succ k ih =>
    apply measurable_from_prod_countable_right (α := Fin n) (β := ℝ × Tape n k)
    intro i
    exact Measurable.ite (measurableSet_lt measurable_const measurable_fst)
      measurable_const ((ih (flip i x)).comp measurable_snd)

-- REPORTS
end SK
end
end
#check SK.stay_mul
#print axioms SK.stay_mul
#check SK.path_initial
#print axioms SK.path_initial
#check SK.path_final
#print axioms SK.path_final
#check SK.jump_meas
#print axioms SK.jump_meas
#check SK.path_meas
#print axioms SK.path_meas
