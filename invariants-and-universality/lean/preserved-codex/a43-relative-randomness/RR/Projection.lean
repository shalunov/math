import RR.Weights
open Set Filter MeasureTheory RR.Fetch RR.Laws RR.Cube RR.Fourier
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.MissingMass
open InvariantsUniversality.Chapter8.ClassHitTests (rawXor)
open scoped Classical ENNReal
namespace RR.Decor
noncomputable section

theorem small_closed (q : ℕ → Point) (d : ℕ) {k : Tape → ℕ} (m : Measurable k)
    (U : Set Point) (l : ∀ᵐ v ∂fairHaar, q (k v) ∈ U) :
    (∫ v, |proj (patch d) v (k v)| ∂fairHaar)^2 ≤ (law q d : Measure Point).real U := by
  have a := bounded_proj d m
  have b : 0 ≤ energyAt (fun v => |proj (patch d) v (k v)|)
      (mean fun v => |proj (patch d) v (k v)|) := integral_nonneg fun _ => sq_nonneg _
  have u := (le_add_of_nonneg_left (a:= (mean fun v => |proj (patch d) v (k v)|)^2) b).trans
    (variance_id a).le
  unfold second at u
  simp only [sq_abs] at u
  apply u.trans
  apply le_trans _ (at_least q d U)
  unfold wt
  rw [← integral_finsetSum _ (fun i _ => proj_int d i)]
  apply integral_mono_of_nonneg (Eventually.of_forall (fun _ => sq_nonneg _))
    (integrable_finsetSum _ (fun i _ => proj_int d i))
  filter_upwards [l] with v hv
  change proj (patch d) v (k v) ^ 2 ≤ ∑ i ∈ inside q d U, proj (patch d) v i ^ 2
  by_cases t : k v < d.unpair.1
  · exact Finset.single_le_sum (f:=fun i => proj (patch d) v i ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr t,hv⟩)
  rw [far _ _ (le_of_not_gt t),zero_pow (by decide : 2 ≠ 0)]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem join_preserves : MeasurePreserving InvariantsUniversality.Chapter8.MissingMass.join (fairHaar.prod fairHaar) fairHaar := by
  refine ⟨join_continuous.measurable,?_⟩
  change InvariantsUniversality.Chapter8.ClassHitTests.fairPair.map _ = _
  rw [← split_measurePreserving.map_eq,Measure.map_map join_continuous.measurable
    split_continuous.measurable,show InvariantsUniversality.Chapter8.MissingMass.join ∘ split = id from funext join_split,Measure.map_id]

theorem test_meas {U : Set Tape} (h : MeasurableSet U) :
    Measurable (fun p : Tape × Tape => test U p.1 p.2) :=
  (measurable_const.indicator h).comp join_continuous.measurable

theorem test_int {U : Set Tape} (h : MeasurableSet U) (v : Tape) :
    Integrable (test U v) fairHaar :=
  Bound.int (M:=1) ⟨(test_meas h).comp (measurable_const.prodMk measurable_id),range_test U v⟩

theorem abs_one (i : ℕ) (w : Tape) : |char (one i) w| = 1 := by
  simp only [one,char,Finset.prod_singleton,bit]
  split <;> simp

theorem test_char_int {U : Set Tape} (h : MeasurableSet U) (v : Tape) (i : ℕ) :
    Integrable (fun w => test U v w * char (one i) w) fairHaar := by
  have m : Measurable (test U v) := (test_meas h).comp (measurable_const.prodMk measurable_id)
  apply (test_int h v).mono ((m.mul (cont _).measurable).aestronglyMeasurable)
  exact Eventually.of_forall fun w => by simp [Real.norm_eq_abs,abs_one]

theorem joint_mean {U : Set Tape} (h : MeasurableSet U) :
    Integrable (fun v => ∫ w, test U v w ∂fairHaar) fairHaar ∧
    (∫ v, ∫ w, test U v w ∂fairHaar ∂fairHaar) = fairHaar.real U := by
  have b : Integrable (fun p : Tape × Tape => test U p.1 p.2) (fairHaar.prod fairHaar) :=
    (integrable_const (1:ℝ)).indicator (join_preserves.measurable h)
  refine ⟨b.integral_prod_left,?_⟩
  rw [← integral_prod _ b,← join_preserves.measureReal_preimage h.nullMeasurableSet,
    ← integral_indicator_one (join_preserves.measurable h)]
  rfl

theorem abs_proj (U : Set Tape) (v : Tape) (i : ℕ) (h : MeasurableSet U) :
    |proj U v i| ≤ ∫ w, test U v w ∂fairHaar := by
  apply abs_integral_le_integral_abs.trans
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) (test_int h v)
  exact Eventually.of_forall fun w => by
    simp only [abs_mul,abs_one,mul_one,abs_of_nonneg (range_test U v w).1,le_refl]

theorem transfer {U : Set Tape} (h : MeasurableSet U) {d : ℕ} (s : patch d ⊆ U)
    {k : Tape → ℕ} (m : Measurable k) :
    (∫ v, |proj U v (k v)| ∂fairHaar) ≤
      (∫ v, |proj (patch d) v (k v)| ∂fairHaar) + fairHaar.real (U \ patch d) := by
  have g := (clopen d).1.measurableSet
  obtain ⟨a,b⟩ := joint_mean (h.diff g)
  rw [← b,← integral_add (bounded_proj d m).int a]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
    ((bounded_proj d m).int.add a)
  apply Eventually.of_forall
  intro v
  have e : proj U v (k v) = proj (patch d) v (k v) + proj (U \ patch d) v (k v) := by
    unfold proj coeff
    rw [← integral_add (test_char_int g v _) (test_char_int (h.diff g) v _)]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro w
    by_cases l : join (v,w) ∈ patch d
    · simp [test,l,s l]
    simp [test,Set.indicator,l]
  simp only [Pi.add_apply,e]
  exact (abs_add_le _ _).trans (add_le_add_right (abs_proj _ v (k v) (h.diff g)) _)

end
end RR.Decor
