import Linear
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

namespace IU17101

open TopologicalSpace

/-- Select the first point of a dense sequence whose image is within the
prescribed open tolerance of the ambient mean. The selection is Borel,
and the accumulated multiplication error is at most half the old defect. -/
theorem retract_average (G Q : MG) (π : Representation Q) (f : G → Q) (D : ℝ)
    (hD : 0 < D) (hs : D ≤ 1 / 16) (A : G → π.E)
    (hm : @Measurable G π.E (borel G) (borel π.E) A)
    (hclose : ∀ x, ‖A x - π.map (f x)‖ ≤ D)
    (hproj : ∀ x, ∃ w : Q, ‖π.map w - A x‖ < D / 16)
    (hdef : ∀ x y, ‖A (x * y) - A x * A y‖ ≤ 2 * D ^ 2) :
    ∃ g : G → Q, @Measurable G Q (borel G) (borel Q) g ∧
      (∀ x y, ‖π.map (g (x * y)) - π.map (g x * g y)‖ ≤ D / 2) ∧
      (∀ x, ‖π.map (g x) - π.map (f x)‖ ≤ 2 * D) := by
  classical
  let _ : MeasurableSpace G := borel G
  let _ : MeasurableSpace Q := borel Q
  let _ : MeasurableSpace π.E := borel π.E
  let _ : BorelSpace π.E := ⟨rfl⟩
  have hit (x : G) : ∃ n : ℕ, ‖π.map (denseSeq Q n) - A x‖ < D / 16 := by
    have ho : IsOpen {w : Q | ‖π.map w - A x‖ < D / 16} :=
      isOpen_lt (π.cont.sub continuous_const).norm continuous_const
    exact (denseRange_denseSeq Q).exists_mem_open ho (hproj x)
  have cells (n : ℕ) : MeasurableSet {x : G | ‖π.map (denseSeq Q n) - A x‖ < D / 16} := by
    have ho : IsOpen {v : π.E | ‖π.map (denseSeq Q n) - v‖ < D / 16} :=
      isOpen_lt (continuous_const.sub continuous_id).norm continuous_const
    exact ho.measurableSet.preimage hm
  let g (x : G) := denseSeq Q (Nat.find (hit x))
  have hg (x : G) : ‖π.map (g x) - A x‖ ≤ D / 16 := (Nat.find_spec (hit x)).le
  have hA (x : G) : ‖A x‖ ≤ 2 := by
    exact (norm_le_norm_sub_add _ (π.map (f x))).trans
      ((add_le_add (hclose x) (π.norm_le _)).trans (by linarith only [hs]))
  refine ⟨g, (measurable_from_nat (f := denseSeq Q)).comp (measurable_find hit cells), ?_, ?_⟩
  · intro x y
    rw [map_mul]
    have hx : ‖A x * A y - π.map (g x) * A y‖ ≤ D / 16 * 2 := by
      rw [norm_sub_rev, ← sub_mul]
      exact (norm_mul_le _ _).trans (mul_le_mul (hg x) (hA y) (norm_nonneg _) (by positivity))
    have hy : ‖π.map (g x) * A y - π.map (g x) * π.map (g y)‖ ≤ 1 * (D / 16) := by
      rw [norm_sub_rev, ← mul_sub]
      exact (norm_mul_le _ _).trans (mul_le_mul (π.norm_le _) (hg y) (norm_nonneg _) zero_le_one)
    have hmprod := (norm_sub_le_norm_sub_add_norm_sub _ (π.map (g x) * A y) _).trans
      (add_le_add hx hy)
    have he := (norm_sub_le_norm_sub_add_norm_sub _ (A x * A y) _).trans
      (add_le_add (hdef x y) hmprod)
    apply (norm_sub_le_norm_sub_add_norm_sub _ (A (x * y)) _).trans
    apply (add_le_add (hg (x * y)) he).trans
    linarith only [hD, mul_le_mul_of_nonneg_left hs hD.le]
  · intro x
    apply (norm_sub_le_norm_sub_add_norm_sub _ (A x) _).trans
    exact (add_le_add (hg x) (hclose x)).trans (by linarith only [hD])

end IU17101
