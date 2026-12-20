module
public import SKClock

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator
namespace SK

variable {n : ℕ}
variable {β s t Γ : ℝ} {k : ℕ} {w : Tape n k} {d : Cube n → ℝ}

theorem misses_ae (n k : ℕ) (β a : ℝ) : ∀ᵐ w ∂baseTape n β k, misses a k w := by
  induction k with
  | zero => exact Eventually.of_forall fun _ => trivial
  | succ k ih =>
    have ht : ∀ᵐ u ∂volume.restrict (Ioo 0 β), u ≠ a :=
      ae_restrict_of_ae (by rw [ae_iff]; simp)
    rw [baseTape]
    apply Measure.quasiMeasurePreserving_snd.ae
      (p := fun z : ℝ × Tape n k => z.1 ≠ a ∧ misses a k z.2)
    exact (Measure.quasiMeasurePreserving_fst.ae ht).and
      (Measure.quasiMeasurePreserving_snd.ae ih)

theorem density_meas (d : Cube n → ℝ) (Γ β : ℝ) (x : Cube n) (k : ℕ)
    {A : Type} [MeasurableSpace A] {r : A → ℝ} {z : A → Tape n k}
    (hr : Measurable r) (hz : Measurable z) :
    Measurable (fun a => dyWeight d Γ β (r a) x k (z a)) := by
  induction k generalizing x A with
  | zero => simp only [dyWeight,stay]; exact ((hr.sub measurable_const).mul measurable_const).exp
  | succ k ih =>
    have H : Measurable (fun p : ℝ × (Fin n × ℝ × Tape n k) =>
        dyWeight d Γ β p.1 x (k+1) p.2) := by
      have J : Measurable (fun p : Fin n × (ℝ × ℝ × Tape n k) =>
          dyWeight d Γ β p.2.1 x (k+1) (p.1,p.2.2)) := by
        apply measurable_from_prod_countable_right
        intro i
        simp only [dyWeight,stay]
        exact Measurable.ite ((measurableSet_lt measurable_fst measurable_snd.fst).inter
          (measurableSet_lt measurable_snd.fst measurable_const))
          (((((measurable_fst.sub measurable_snd.fst).mul measurable_const).exp).mul
            measurable_const).mul (ih (Micro.flip i x) measurable_snd.fst measurable_snd.snd)) measurable_const
      exact J.comp (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd))
    exact H.comp (hr.prodMk hz)

theorem density_support (x : Cube n) (h : ¬valid β s k w) :
    dyWeight d Γ β s x k w = 0 := by
  induction k generalizing s x with
  | zero => exact (h trivial).elim
  | succ k ih =>
    change Fin n × ℝ × Tape n k at w
    simp only [valid] at h
    simp only [dyWeight]
    split
    · next a => rw [ih _ (fun b => h ⟨a.1,a.2,b⟩),mul_zero]
    · rfl

theorem density_nn (hg : 0 ≤ Γ) (d : Cube n → ℝ) (β s : ℝ) (x : Cube n) (k : ℕ)
    (w : Tape n k) : 0 ≤ dyWeight d Γ β s x k w := by
  induction k generalizing s x with
  | zero => exact (Real.exp_pos _).le
  | succ k ih =>
    change Fin n × ℝ × Tape n k at w
    simp only [dyWeight]
    split
    · exact mul_nonneg (mul_nonneg (Real.exp_pos _).le hg) (ih _ _ _)
    · exact le_rfl

theorem path_integrable (d : Cube n → ℝ) (x : Cube n) (k : ℕ) (w : Tape n k)
    (a b : ℝ) : IntervalIntegrable (fun t => d (pathAt t x k w)) volume a b := by
  induction k generalizing x with
  | zero => simp only [pathAt]; exact intervalIntegrable_const
  | succ k ih =>
    change Fin n × ℝ × Tape n k at w
    rw [intervalIntegrable_iff]
    simp only [pathAt,apply_ite d]
    have e : Integrable (fun _ : ℝ => d x) (volume.restrict (Set.uIoc a b)) :=
      intervalIntegrable_iff.mp intervalIntegrable_const
    classical
    exact Integrable.piecewise (measurableSet_Iio (a := w.2.1)).nullMeasurableSet e.integrableOn
      (intervalIntegrable_iff.mp (ih (Micro.flip w.1 x) w.2.2)).integrableOn

theorem density_formula (x : Cube n) (h : valid β s k w) :
    dyWeight d Γ β s x k w =
      Γ^k * Real.exp (-(∫ t in s..β, d (pathAt t x k w))) := by
  induction k generalizing s x with
  | zero =>
    simp only [dyWeight,stay,pathAt,pow_zero,one_mul,intervalIntegral.integral_const,
      smul_eq_mul,neg_mul_eq_neg_mul,neg_sub]
  | succ k ih =>
    change Fin n × ℝ × Tape n k at w
    simp only [valid] at h
    let u := w.2.1
    have hp := path_integrable d x (k+1) w
    have h1 : (∫ t in s..u, d (pathAt t x (k+1) w)) = (u-s)*d x := by
      rw [intervalIntegral.integral_of_le h.1.le,
        ← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume))]
      calc
        _ = ∫ _ in Ioo s u, d x := by
          apply setIntegral_congr_fun measurableSet_Ioo
          intro t ht
          simp only [pathAt,if_pos ht.2]
        _ = _ := by rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
          ← intervalIntegral.integral_of_le h.1.le, intervalIntegral.integral_const,smul_eq_mul]
    have h2 : (∫ t in u..β, d (pathAt t x (k+1) w)) =
        ∫ t in u..β, d (pathAt t (Micro.flip w.1 x) k w.2.2) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le h.2.1.le] at ht
      simp only [pathAt,if_neg (not_lt.mpr ht.1)]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hp s u) (hp u β),h1,h2]
    simp only [dyWeight,if_pos (And.intro h.1 h.2.1),ih _ h.2.2,stay]
    rw [neg_add,Real.exp_add,← neg_mul,neg_sub,pow_succ]
    unfold u
    ring

-- REPORTS
end SK
end
end
#check SK.misses_ae
#print axioms SK.misses_ae
#check SK.density_meas
#print axioms SK.density_meas
#check SK.density_support
#print axioms SK.density_support
#check SK.density_nn
#print axioms SK.density_nn
#check SK.path_integrable
#print axioms SK.path_integrable
#check SK.density_formula
#print axioms SK.density_formula
