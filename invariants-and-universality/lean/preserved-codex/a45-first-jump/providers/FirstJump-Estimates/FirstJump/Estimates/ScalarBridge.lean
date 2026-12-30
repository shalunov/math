import FirstJump.Estimates.Coded
import FirstJump.Scalar

/-! Discharge the marginal, continuity and joint-density obligations
using the actual two-coefficient scalar map. -/
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal NNReal
noncomputable section
namespace FirstJump.Estimates

variable {l k n : ℕ} {s : Coding.Schedule} {H : Coding.Field} {w z : Tape}

theorem strip_marginal (hl : 3 ≤ l) :
    Marginal Scalar.T (Scalar.strip l) (ENNReal.ofReal (Scalar.c l)) := by
  refine ⟨ENNReal.ofReal_ne_top,fun w _ => Scalar.measurable_T_left w,?_,
    fun _ hw => Scalar.marginal hl hw⟩
  intro w hw
  filter_upwards [Scalar.ae_continuousAt_T (Scalar.strip_interior hl hw)] with r hr
  have h : ContinuousAt (fun u : Tape => (r,u)) w :=
    (continuous_const.prodMk continuous_id).continuousAt
  exact ContinuousAt.comp (f := fun u : Tape => (r,u))
    (g := fun p : Pair => Scalar.T p.1 p.2) hr h

def upper (H : Coding.Field) (s : Coding.Schedule) (p : Fin k → Bool)
    (n : ℕ) (q : Selector) : Tape → Tape → ℝ :=
  S (coded s) Scalar.T (prefixPair p) (rep H n) q

theorem estimate_at (h : Coding.Bounds H) (good : Coding.Good H s)
    (hl : 3 ≤ l) (hn : 1 ≤ n) {B : Field}
    (hB : LowerSemicontinuous (Function.uncurry B))
    (hb : ∀ a y, B a y ∈ Icc (0 : ℝ) 1)
    (hmaj : ∀ a, ∀ᵐ y ∂ν, B a y ≤ H n a y) (p : Fin k → Bool) (q : Selector) :
    TendstoUniformly (fun d (b : Tape × ↥(Scalar.strip l)) =>
      expectation p q Scalar.T b.2.val (Coding.vd s d b.1) (rep H n))
      (fun b => upper H s p n q b.1 b.2.val) atTop ∧
    Continuous (fun b : Tape × ↥(Scalar.strip l) => upper H s p n q b.1 b.2.val) ∧
    ∀ x w, w ∈ Scalar.strip l → expectation p q Scalar.T w (Coding.v s x) B ≤
      upper H s p n q x w :=
  coded_estimate h good (strip_marginal hl) hn hB hb hmaj p q

theorem upper_continuous (h : Coding.Bounds H) (good : Coding.Good H s)
    (hl : 3 ≤ l) (hn : 1 ≤ n) (p : Fin k → Bool) (q : Selector) :
    Continuous (fun b : Tape × ↥(Scalar.strip l) => upper H s p n q b.1 b.2.val) :=
  ((coding_rows h good).row n hn).continuous (strip_marginal hl) (prefixPair_clopen p) q

theorem finite_continuous (h : Coding.Bounds H) (good : Coding.Good H s)
    (hl : 3 ≤ l) (hn : 1 ≤ n) (p : Fin k → Bool) (q : Selector) (d : ℕ) :
    Continuous (fun b : Tape × ↥(Scalar.strip l) =>
      expectation p q Scalar.T b.2.val (Coding.vd s d b.1) (rep H n)) := by
  have row := (coding_rows h good).row n hn
  have hp := prefixPair_clopen p
  have heq : (fun b : Tape × ↥(Scalar.strip l) =>
      expectation p q Scalar.T b.2.val (Coding.vd s d b.1) (rep H n)) =
      fun b => finiteMean (coded s) Scalar.T (prefixPair p) (rep H n) q d b.1 b.2.val := by
    funext b
    rw [expectation_eq,tapeMean_eq,finiteMean_eq row (strip_marginal hl) hp q d _ _ b.2.property]
    rfl
  rw [heq]
  exact ((level_stage s d).raw_continuous q hp.isClosed.measurableSet
    (strip_marginal hl) row.integrable).const_mul _

theorem density_real (w z : Tape) :
    (ENNReal.ofReal (Scalar.A w z)).toReal = Scalar.A w z := by
  have hg (x : Tape) : 0 ≤ Scalar.g (Scalar.val x) :=
    mul_nonneg (Scalar.val_mem _).1 (sub_nonneg.mpr (Scalar.val_mem _).2)
  exact ENNReal.toReal_ofReal (inv_nonneg.mpr (mul_nonneg
    (mul_nonneg (mul_nonneg (sq_nonneg _) (hg w)) (hg z)) (abs_nonneg _)))

theorem average_at (hl : 3 ≤ l) (hw : w ∈ Scalar.strip l) (hz : z ∈ Scalar.strip l)
    (hne : Scalar.val w ≠ Scalar.val z) {q : Selector} (hm : q.Matches Scalar.T z)
    {g : Pair → ℝ} (hg : Integrable g ν) :
    (∫ r, |q.A g r (Scalar.T r w)| ∂μ) ≤
      Scalar.A w z * ∫ y, |g y| ∂ν := by
  rw [← density_real w z]
  exact Selector.integral_abs_A ENNReal.ofReal_ne_top (Scalar.measurable_T_left w)
    (Scalar.measurable_T_left z) hm (Scalar.joint (Scalar.strip_interior hl hw)
      (Scalar.strip_interior hl hz) hne) hg

open InvariantsUniversality.Chapter8.ClassHitTests (bitCylinder)

theorem bound_at (h : Coding.Bounds H) (good : Coding.Good H s) (hn : 1 ≤ n)
    (hl : 3 ≤ l) (hw : w ∈ Scalar.strip l) (hz : z ∈ Scalar.strip l)
    (hne : Scalar.val w ≠ Scalar.val z) {q : Selector} (hm : q.Matches Scalar.T z)
    (p : Fin k → Bool) (x : Tape) (D : ℕ) :
    0 ≤ upper H s p n q x w ∧ upper H s p n q x w ≤
      (Scalar.A w z / μ.real (bitCylinder p)) *
        ((Coding.layer s D).parents.card * half n + 2 * half D) := by
  rw [← prefixPair_mass,← density_real w z]
  have a := coding_rows h good
  exact separation_bound (a.row n hn) (a.nonneg n hn) (a.small n hn)
    (strip_marginal hl) (prefixPair_clopen p) hw hz ENNReal.ofReal_ne_top
    (Scalar.joint (Scalar.strip_interior hl hw) (Scalar.strip_interior hl hz) hne) hm x D

theorem sup_bound_at (h : Coding.Bounds H) (good : Coding.Good H s) (hn : 1 ≤ n)
    (hl : 3 ≤ l) (hw : w ∈ Scalar.strip l) (hz : z ∈ Scalar.strip l)
    (hne : Scalar.val w ≠ Scalar.val z) (p : Fin k → Bool) (x : Tape) (D : ℕ) :
    sSup {b : ℝ | ∃ q : Selector, q.Matches Scalar.T z ∧ upper H s p n q x w = b} ≤
      (Scalar.A w z / μ.real (bitCylinder p)) *
        ((Coding.layer s D).parents.card * half n + 2 * half D) := by
  apply csSup_le
  · let q : Selector := ⟨0,0,fun _ => none⟩
    exact ⟨_,q,Eventually.of_forall (fun _ => Or.inl rfl),rfl⟩
  · rintro _ ⟨q,hm,rfl⟩
    exact (bound_at h good hn hl hw hz hne hm p x D).2

theorem separate_uniform (h : Coding.Bounds H) (good : Coding.Good H s)
    (hl : 3 ≤ l) (hw : w ∈ Scalar.strip l) (hz : z ∈ Scalar.strip l)
    (hne : Scalar.val w ≠ Scalar.val z) (p : Fin k → Bool) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x (q : Selector), q.Matches Scalar.T z →
      upper H s p n q x w ∈ Ico (0 : ℝ) ε :=
  separate_all (coding_rows h good) (strip_marginal hl) (prefixPair_clopen p) hw hz
    ENNReal.ofReal_ne_top (Scalar.joint (Scalar.strip_interior hl hw)
      (Scalar.strip_interior hl hz) hne) hε

theorem separate_at (h : Coding.Bounds H) (good : Coding.Good H s)
    (hl : 3 ≤ l) (hw : w ∈ Scalar.strip l) (hz : z ∈ Scalar.strip l)
    (hne : Scalar.val w ≠ Scalar.val z) (p : Fin k → Bool) (x : Tape) :
    Tendsto (fun n => sSup {b : ℝ | ∃ q : Selector,
      q.Matches Scalar.T z ∧ upper H s p n q x w = b}) atTop (𝓝 0) :=
  separate_tape (coding_rows h good) (strip_marginal hl) hw hz ENNReal.ofReal_ne_top
    (Scalar.joint (Scalar.strip_interior hl hw) (Scalar.strip_interior hl hz) hne) p x

end FirstJump.Estimates
