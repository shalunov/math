import RR.Bessel
import Mathlib.MeasureTheory.Integral.Prod
open Set Filter MeasureTheory RR.Fetch RR.Laws RR.Cube RR.Fourier
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.MissingMass
open InvariantsUniversality.Chapter8.ClassHitTests (rawXor)
open scoped Classical ENNReal
namespace RR.Decor
noncomputable section

theorem coeff_meas (U : Set Tape) (h : MeasurableSet U) {k : Tape → ℕ} (m : Measurable k) :
    Measurable fun v => proj U v (k v) := by
  have t : Measurable (fun p : Tape × Tape => test U p.1 p.2) :=
    (measurable_const.indicator h).comp join_continuous.measurable
  have w : Measurable (fun p : Tape × ℕ => char (one p.2) p.1) :=
    measurable_from_prod_countable_left fun j => (cont (one j)).measurable
  have u := t.mul (w.comp (measurable_snd.prodMk (m.comp measurable_fst)))
  exact (u.stronglyMeasurable.integral_prod_right' (ν:=fairHaar)).measurable

theorem bounded_proj (d : ℕ) {k : Tape → ℕ} (m : Measurable k) :
    Bound 1 (fun v => |proj (patch d) v (k v)|) := by
  refine ⟨continuous_abs.measurable.comp (coeff_meas _ (clopen d).1.measurableSet m),fun v => ⟨abs_nonneg _,?_⟩⟩
  have u := sum_sq d v {k v}
  rw [Finset.sum_singleton] at u
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

def wt (d i : ℕ) := ∫ v, proj (patch d) v i ^ 2 ∂fairHaar

theorem wt_nonneg (d i : ℕ) : 0 ≤ wt d i := integral_nonneg (fun _ => sq_nonneg _)

theorem proj_int (d i : ℕ) :
    Integrable (fun v => proj (patch d) v i ^ 2) fairHaar := by
  simpa only [sq_abs] using (bounded_proj d (measurable_const (a:=i))).sq.int

theorem sum_wt (d : ℕ) (D : Finset ℕ) : ∑ i ∈ D, wt d i ≤ 1 := by
  unfold wt
  rw [← integral_finsetSum D (fun i _ => proj_int d i)]
  exact (integral_mono (integrable_finsetSum D (fun i _ => proj_int d i)) (integrable_const (1:ℝ))
    (fun v => sum_sq d v D)).trans (by simp)

def indices (d : ℕ) := Finset.range d.unpair.1

def atomic (q : ℕ → Point) (d : ℕ) : Measure Point :=
  (∑ i ∈ indices d, ENNReal.ofReal (wt d i) • Measure.dirac (q i)) +
    ENNReal.ofReal (1 - ∑ i ∈ indices d, wt d i) • Measure.dirac (q 0)

def law (q : ℕ → Point) (d : ℕ) : Law := ⟨atomic q d,⟨by
  simp only [atomic,Measure.add_apply,Measure.finsetSum_apply,Measure.smul_apply,measure_univ,
    smul_eq_mul,mul_one,← ENNReal.ofReal_sum_of_nonneg (fun i _ => wt_nonneg d i)]
  rw [← ENNReal.ofReal_add (Finset.sum_nonneg (fun i _ => wt_nonneg d i))
    (sub_nonneg.mpr (sum_wt d _)),add_sub_cancel,ENNReal.ofReal_one]⟩⟩

def inside (q : ℕ → Point) (d : ℕ) (U : Set Point) :=
  (indices d).filter (fun i => q i ∈ U)

theorem at_least (q : ℕ → Point) (d : ℕ) (U : Set Point) :
    ∑ i ∈ inside q d U, wt d i ≤ (law q d : Measure Point).real U := by
  have b : ENNReal.ofReal (∑ i ∈ inside q d U, wt d i) ≤ (law q d : Measure Point) U := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => wt_nonneg d i)]
    change _ ≤ atomic q d U
    rw [atomic,Measure.add_apply,Measure.finsetSum_apply]
    apply le_add_right
    unfold inside
    rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro i _
    by_cases h : q i ∈ U <;> simp [Measure.smul_apply,Measure.dirac_apply,h]
  exact (ENNReal.toReal_ofReal (Finset.sum_nonneg (fun i _ => wt_nonneg d i))).ge.trans
    (ENNReal.toReal_mono (measure_ne_top _ _) b)

end
end RR.Decor
