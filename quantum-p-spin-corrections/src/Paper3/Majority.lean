module

public import Localized4
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace Paper3.Lap
open Cut Thermo
attribute [local instance] PiCountable.metricSpace
variable {n p : ℕ} {β Γ : ℝ}
def balance (β : ℝ) (w : Loop) := ∫ t in Set.Icc (0:ℝ) β, pm (Paper3.value w t)
def orient (β : ℝ) (w : Loop) :=
  if balance β w = 0 then w.1 else decide (0 < balance β w)
def shape (β : ℝ) (w : Loop) := if orient β w then w else reflect w
def fair := ENNReal.ofReal (1/2) • (Measure.dirac false + Measure.dirac true)

theorem involution : Function.Involutive reflect := by
  intro w
  simp [reflect]

theorem flip_meas : Measurable reflect :=
  ((measurable_of_countable Bool.not).comp measurable_fst).prodMk measurable_snd

theorem flip_preserving (β Γ : ℝ) : MeasurePreserving reflect (bare β Γ) (bare β Γ) := by
  refine ⟨flip_meas,?_⟩
  ext A hA
  rw [Measure.map_apply flip_meas hA,bare,Measure.sum_apply _ (flip_meas hA),Measure.sum_apply _ hA]
  apply tsum_congr
  intro k
  simp only [Measure.smul_apply,Measure.add_apply,
    Measure.map_apply (encode_meas _ _) (flip_meas hA),Measure.map_apply (encode_meas _ _) hA]
  rw [add_comm]
  rfl

theorem balance_meas (β : ℝ) : Measurable (balance β) :=
  (((measurable_of_countable pm).comp measurable_value).stronglyMeasurable.integral_prod_right'
    (ν:=clock β)).measurable

theorem orient_meas (β : ℝ) : Measurable (orient β) := by
  apply Measurable.ite (measurableSet_eq_fun (balance_meas β) measurable_const) measurable_fst
  have h := measurableSet_lt (measurable_const (a:=(0:ℝ))) (balance_meas β)
  simpa using (Measurable.ite h (measurable_const (a:=true)) (measurable_const (a:=false)))

theorem shape_meas (β : ℝ) : Measurable (shape β) :=
  Measurable.ite (measurableSet_eq_fun (orient_meas β) measurable_const) measurable_id flip_meas

theorem flip_balance (β : ℝ) (w : Loop) : balance β (reflect w) = -balance β w := by
  rw [balance,balance,← integral_neg]
  apply integral_congr_ae
  filter_upwards with t
  have h (b c : Bool) : pm (xor (!b) c) = -pm (xor b c) := by
    cases b <;> cases c <;> norm_num [pm]
  exact h w.1 (decide ((∑ j ∈ range (2*w.2.1), if w.2.2 j ≤ t then 1 else 0 : ℕ) % 2 = 1))

theorem flip_orient (β : ℝ) (w : Loop) : orient β (reflect w) = !orient β w := by
  rw [orient,orient,flip_balance]
  rcases lt_trichotomy (balance β w) 0 with h|h|h
  · simp [h,h.ne,not_lt.mpr h.le]
  · simp [h,reflect]
  simp [h,h.ne',not_lt.mpr h.le]

theorem flip_shape (β : ℝ) (w : Loop) : shape β (reflect w) = shape β w := by
  rw [shape,shape,flip_orient,involution w]
  cases orient β w <;> rfl

theorem shape_positive (β : ℝ) (w : Loop) :
    orient β (shape β w) = true ∧ balance β (shape β w) = |balance β w| := by
  unfold shape
  split
  next h =>
    refine ⟨h,(abs_of_nonneg ?_).symm⟩
    by_contra! hh
    simp [orient,hh.ne,not_lt.mpr hh.le] at h
  next h =>
    rw [flip_orient,flip_balance,abs_of_nonpos]
    · simp [h]
    by_contra! hh
    simp [orient,hh.ne',hh] at h

theorem recover (β : ℝ) (w : Loop) :
    (if orient β w then shape β w else reflect (shape β w)) = w := by
  unfold shape
  cases orient β w <;> simp [involution w]
end Paper3.Lap
