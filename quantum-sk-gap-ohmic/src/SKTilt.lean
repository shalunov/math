module
public import SKOpenPath

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator
namespace SK

variable {n : ℕ}
def pathLog (d : Cube n → ℝ) (β : ℝ) (p : History n) :=
  Real.log (dyWeight d 1 β 0 p.start p.count p.tape)

theorem pathLog_meas (d : Cube n → ℝ) (β : ℝ) : Measurable (pathLog d β) :=
  histories fun x k => (density_meas d 1 β x k (z := id) (r := fun _ => 0)
    measurable_const measurable_id).log

theorem act_valid (d : Cube n → ℝ) {β : ℝ} (p : History n)
    (h : valid β 0 p.count p.tape) :
    pathLog d β p = -(∫ t in (0:ℝ)..β, d (spinPath p t)) := by
  rw [pathLog,density_formula _ h,one_pow,one_mul,Real.log_exp]
  rfl

theorem act_invalid (d : Cube n → ℝ) {β : ℝ} (p : History n)
    (h : ¬valid β 0 p.count p.tape) : pathLog d β p = 0 := by
  rw [pathLog,density_support _ h,Real.log_zero]

theorem act_cap (d : Cube n → ℝ) {β C : ℝ} (hb : 0 ≤ β) (hc : ∀ x, |d x| ≤ C)
    (p : History n) : |pathLog d β p| ≤ β * C := by
  by_cases h : valid β 0 p.count p.tape
  · rw [act_valid _ _ h,abs_neg,← Real.norm_eq_abs]
    have q := intervalIntegral.norm_integral_le_of_norm_le
      (f := fun t => d (spinPath p t)) (g := fun _ => C) (μ := volume) hb
      (Eventually.of_forall fun t _ => (Real.norm_eq_abs _).le.trans (hc _))
      intervalIntegrable_const
    simpa using q
  · rw [act_invalid _ _ h,abs_zero]
    exact mul_nonneg hb ((abs_nonneg _).trans (hc p.start))

theorem act_le (d : Cube n → ℝ) {β : ℝ} (hb : 0 ≤ β) (p : History n) :
    pathLog d β p ≤ β * sizeD d :=
  (le_abs_self _).trans (act_cap d hb (fun x =>
    single_le_sum (f := fun z => |d z|) (fun _ _ => abs_nonneg _) (mem_univ x)) p)

theorem tilt_batch (d : Cube n → ℝ) {Γ : ℝ} (hg : 0 ≤ Γ) (β : ℝ)
    (x y : Cube n) (k : ℕ) :
    (∫ p, (Real.exp (pathLog d β p) : ℂ) ∂openBatch 0 Γ β x y k) =
      layer d Γ β 0 x y [] k := by
  rw [openBatch,integral_map (f := fun p => (Real.exp (pathLog d β p) : ℂ))
    (measurable_record x k).aemeasurable
    ((Complex.continuous_ofReal.measurable.comp (pathLog_meas d β).exp).aestronglyMeasurable),
    integral_withDensity_eq_integral_toReal_smul (arc_meas 0 Γ β x y k)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  refine Eventually.of_forall fun w => ?_
  simp only [arcWeight,Complex.real_smul,ray,observe]
  split
  · rw [ENNReal.toReal_ofReal (density_nn hg _ _ _ _ _ _)]
    by_cases h : valid β 0 k w
    · rw [act_valid _ _ (show valid β 0 (record x k w).count (record x k w).tape from h),
        density_formula x h,density_formula x h]
      simp [spinPath,record,trajectory]
    · rw [density_support _ h,density_support _ h];simp
  · simp

theorem tilt_entry (d : Cube n → ℝ) {Γ β : ℝ} (hg : 0 ≤ Γ) (hb : 0 ≤ β)
    (x y : Cube n) :
    (∫ p, (Real.exp (pathLog d β p) : ℂ) ∂openStart 0 Γ β x y) =
      energyExp (ham d Γ) (-β) x y := by
  have := open_finite 0 hg hb x y
  have hi : Integrable (fun p => (Real.exp (pathLog d β p) : ℂ)) (openStart 0 Γ β x y) :=
    (integrable_const (Real.exp (β * sizeD d))).mono'
      (Complex.continuous_ofReal.measurable.comp (pathLog_meas d β).exp).aestronglyMeasurable
      (Eventually.of_forall fun p => by
        rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr (act_le d hb p))
  have hm := (hasSum_integral_measure (μ := openBatch 0 Γ β x y) hi).tendsto_sum_nat
  simp_rw [tilt_batch d hg β x y] at hm
  simpa only [markedM,propM_energy,sub_zero,openStart] using
    tendsto_nhds_unique hm (marked_series d Γ β le_rfl x y (m := []) hb)

-- REPORTS
end SK
end
end
#check SK.pathLog_meas
#print axioms SK.pathLog_meas
#check SK.act_valid
#print axioms SK.act_valid
#check SK.act_invalid
#print axioms SK.act_invalid
#check SK.act_cap
#print axioms SK.act_cap
#check SK.act_le
#print axioms SK.act_le
#check SK.tilt_batch
#print axioms SK.tilt_batch
#check SK.tilt_entry
#print axioms SK.tilt_entry
