import FirstJump.Estimates.Continuity

/-! The interface to finite-list sampling. The history law is in the t variable
alone. It has no selector, scalar transformation, test level, or upper field. -/
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal NNReal
noncomputable section
namespace FirstJump.Estimates

structure Lists where
  State : Type
  states : Finset State
  parent : State → Tape
  size : State → ℕ
  child : (e : State) → Fin (size e) → Tape

def Lists.change (L : Lists) (e : L.State) (F : Tape → ℝ) : ℝ :=
  (∑ i, F (L.child e i)) / (L.size e : ℝ) - F (L.parent e)

def Lists.delta (L : Lists) (H : Field) (e : L.State) (y : Pair) : ℝ :=
  L.change e fun a => H a y

def Lists.drift (L : Lists) (H : Field) : ℝ :=
  ∑ e ∈ L.states, ∫ y, |L.delta H e y| ∂ν

/-- Test the conditional law of consecutive stages against an arbitrary
function on vertices. The coefficients are the masses of past histories. -/
def Lists.History (L : Lists) (P : Set Pair) (v u : Family) : Prop :=
  ∀ x r : Tape, ∃ p : L.State → ℝ, (∀ e ∈ L.states, p e ∈ Icc (0 : ℝ) 1) ∧
    ∀ F : Tape → ℝ,
      (∫ t, P.indicator (fun R => F (u x R) - F (v x R)) (r,t) ∂μ) =
        ∑ e ∈ L.states, p e * L.change e F

variable {P : Set Pair} {H : Field} {v u : Family} {V U : Finset Tape}
  {q : Selector} {f : Tape → Tape} {c : ℝ≥0∞} {L : Lists}

theorem Lists.delta_integrable (L : Lists) (h : ∀ a, Integrable (H a) ν) (e : L.State) :
    Integrable (L.delta H e) ν := by
  have s : Integrable (fun y => ∑ i, H (L.child e i) y) ν :=
    integrable_finsetSum _ fun _ _ => h _
  exact (s.div_const _).sub (h _)

theorem Lists.History.bound (hs : L.History P v u) (H : Field) (x : Tape)
    (f : Tape → Tape) (a : Pair) :
    ‖∫ t, term P f (u x) H (a,t) - term P f (v x) H (a,t) ∂μ‖ ≤
      ∑ e ∈ L.states, |L.delta H e (lift f a)| := by
  obtain ⟨p,hp,eq⟩ := hs x a.1
  have idt : (fun t => term P f (u x) H (a,t) - term P f (v x) H (a,t)) =
      fun t => P.indicator (fun R => H (u x R) (lift f a) - H (v x R) (lift f a)) (a.1,t) := by
    funext t
    by_cases ht : (a.1,t) ∈ P <;> simp [term, sample, out, ht]
  rw [idt, eq (fun b => H b (lift f a)), Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro e he
  rw [abs_mul, abs_of_nonneg (hp e he).1]
  exact mul_le_of_le_one_left (abs_nonneg _) (hp e he).2

/-- The absolute value comes outside the integral over t. Only the resulting
signed state averages are estimated in L¹. -/
theorem raw_step (hp : MeasurableSet P) (hc : c ≠ ∞) (hf : Measurable f)
    (hl : q.law.map (lift f) ≤ c • ν) (hv : Stage v V) (hu : Stage u U)
    (hs : L.History P v u) (h : ∀ a, Integrable (H a) ν) (x : Tape) :
    |raw q P f (u x) H - raw q P f (v x) H| ≤ c.toReal * L.drift H := by
  let D (y : Pair) := ∑ e ∈ L.states, |L.delta H e y|
  have hi : Integrable D ν := integrable_finsetSum _ fun e _ => (L.delta_integrable h e).abs
  have hD : 0 ≤ D := fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have di : Integrable (D ∘ lift f) q.law :=
    ((hi.smul_measure hc).mono_measure hl).comp_measurable (lift_measurable hf)
  have hD' : (∫ y, D y ∂ν) = L.drift H := by
    exact integral_finsetSum _ fun e _ => (L.delta_integrable h e).abs
  have iu := hu.integrable hp hc hf hl h x
  have iv := hv.integrable hp hc hf hl h x
  rw [raw, raw, ← integral_sub iu iv, integral_prod (fun a =>
      term P f (u x) H a - term P f (v x) H a) (iu.sub iv), ← Real.norm_eq_abs, ← hD']
  exact (norm_integral_le_of_norm_le di (Eventually.of_forall (hs.bound H x f))).trans
    (density_integral hc (lift_measurable hf) hl hi hD)

theorem raw_start (hc : c ≠ ∞) (hf : Measurable f)
    (hl : q.law.map (lift f) ≤ c • ν) (hv : Stage v V) (h : ∀ a, Integrable (H a) ν)
    {b : ℝ} (hb : ∀ a, (∫ y, |H a y| ∂ν) ≤ b) (x : Tape) :
    |raw q P f (v x) H| ≤ c.toReal * (V.card * b) := by
  let D (y : Pair) := ∑ a ∈ V, |H a y|
  have hi : Integrable D ν := integrable_finsetSum _ fun a _ => (h a).abs
  have hD : 0 ≤ D := fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hD' : (∫ y, D y ∂ν) ≤ V.card * b := by
    unfold D
    rw [integral_finsetSum _ (fun a _ => (h a).abs)]
    simpa using Finset.sum_le_sum (s := V) fun a _ => hb a
  rw [raw, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (pulled_integrable hc hf hl hi) ?_).trans ?_
  · apply Eventually.of_forall
    intro o
    refine (norm_indicator_le_norm_self _ _).trans ?_
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun a => |H a (out f o)|)
      (fun _ _ => abs_nonneg _) (hv.mem x (sample o))
  · exact (density_integral hc (out_measurable hf) ((out_law hf).le.trans hl) hi hD).trans
      (mul_le_mul_of_nonneg_left hD' ENNReal.toReal_nonneg)

theorem raw_drop (hp : MeasurableSet P) (hc : c ≠ ∞) (hf : Measurable f)
    (hl : q.law.map (lift f) ≤ c • ν) (hv : Stage v V) (h : ∀ a, Integrable (H a) ν)
    (hn : ∀ a, 0 ≤ᵐ[ν] H a) (x : Tape) :
    0 ≤ raw q P f (v x) H ∧ raw q P f (v x) H ≤ raw q univ f (v x) H := by
  have ha := hv.ae hf hl (D := fun a y => 0 ≤ H a y) hn x
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [ha] with o ho
    by_cases hy : sample o ∈ P <;> simp [term,hy,ho]
  · apply integral_mono_ae (hv.integrable hp hc hf hl h x)
      (hv.integrable MeasurableSet.univ hc hf hl h x)
    filter_upwards [ha] with o ho
    by_cases hy : sample o ∈ P <;> simp [term,hy,ho]

end FirstJump.Estimates
