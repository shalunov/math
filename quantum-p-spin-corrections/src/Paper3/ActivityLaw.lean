module

public import Laplace5
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace Paper3.Lap
open Cut Thermo
attribute [local instance] PiCountable.metricSpace
variable {n p : ℕ} {β Γ : ℝ}
open Interp
variable {μ ν : Measure Loop} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {h f : Loop → ℝ} {δ ε r : ℝ}
def moving (x : Loop) : ℝ := if 0 < x.2.1 then 1 else 0

theorem moving_B : B moving := by
  apply B.of_bound (Measurable.ite (measurableSet_lt measurable_const
    measurable_snd.fst) measurable_const measurable_const) (c:=1)
  intro x
  split <;> norm_num

theorem total_moving (w : Paths n) : total moving w = active w := by
  simp only [total,moving,active,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one]

def activityScores (μ : Measure Loop) (p : ℕ) (β r : ℝ) :=
  {v : ℝ | ∃ h, Density μ h ∧ (∫ x, moving x ∂changeLaw μ h) < r ∧
    v = energyP p β (changeLaw μ h)-entropy μ h}

theorem activity_base (hm : 0 < μ.real {atom true}) (p : ℕ) (β : ℝ) (hr : 0 < r) :
    (activityScores μ p β r).Nonempty := by
  let A : Set Loop := {atom true}
  have ha : MeasurableSet A := measurableSet_singleton _
  let h := A.indicator (fun _ => (μ.real A)⁻¹)
  have hb : B h := by
    apply B.of_bound (measurable_const.indicator ha) (c:=|(μ.real A)⁻¹|)
    intro x
    by_cases hx : x ∈ A <;> simp [hx]
  have hd : Density μ h := by
    apply of_bounded hb (Set.indicator_nonneg (fun _ _ => by positivity))
    rw [show h = A.indicator _ from rfl,integral_indicator ha,setIntegral_const,smul_eq_mul]
    exact mul_inv_cancel₀ hm.ne'
  refine ⟨_,h,hd,?_,rfl⟩
  have hh (x : Loop) : h x*moving x = 0 := by
    by_cases hx : x = atom true
    · simp [hx,moving,atom]
    simp [h,A,hx]
  rw [hd.change]
  simpa [hh] using hr

theorem activity_bound (μ : Measure Loop) [IsProbabilityMeasure μ] (p : ℕ) (β r : ℝ) :
    BddAbove (activityScores μ p β r) := by
  refine ⟨(area β).real Set.univ/4,?_⟩
  rintro v ⟨h,hd,_,rfl⟩
  have := hd.prob
  exact (sub_le_self _ hd.nonneg).trans ((abs_le.mp (energy_abs p β _)).2)

theorem Cond.activity {E : Set (Paths n)} (a : Cond μ E h) (hr : 0 < r)
    (he : E ⊆ (mobile n r)ᶜ) : (∫ x, moving x ∂changeLaw μ h) < r := by
  have hn := a.size
  have hp : (0:ℝ)<n := by positivity
  apply lt_of_le_of_lt (a.bound moving_B (r:=((⌈(n:ℝ)*r⌉₊:ℝ)-1)/n) ?_)
  · rw [div_lt_iff₀ hp]
    linarith [Nat.ceil_lt_add_one (mul_pos hp hr).le]
  intro w hw
  rw [total_moving,mul_div_cancel₀ _ hp.ne']
  have ha : (active w:ℝ) < n*r := lt_of_not_ge (he hw)
  have hc : ((active w:ℝ)+1) ≤ ⌈(n:ℝ)*r⌉₊ := by exact_mod_cast Nat.lt_ceil.mpr ha
  linarith

theorem activity_typical (a : (∫ x, moving x ∂ν) < r) {s : ℝ} (hs : s < 1) :
    ∀ᶠ n in atTop, s < (law ν n).real (mobile n r)ᶜ := by
  filter_upwards [tests_typical ν (F:=fun _ : Unit => moving)
    (fun _ => moving_B) (half_pos (sub_pos.mpr a)) hs,eventually_gt_atTop 0] with n hh hn
  obtain ⟨E,_,hp,he⟩ := hh
  refine hp.trans_le (measureReal_mono ?_ (measure_ne_top _ _))
  intro w hw
  have ht := he w hw ()
  rw [avg,probReal_univ,div_one,sampleAvg,total_moving] at ht
  have hu := (div_lt_iff₀ (by positivity : (0:ℝ) < n)).mp (ht.trans_lt (by linarith : _ < r))
  rw [mul_comm] at hu
  exact not_le.mpr hu
end Paper3.Lap
