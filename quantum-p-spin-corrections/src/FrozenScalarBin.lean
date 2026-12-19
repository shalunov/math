module

public import FrozenShapeScore
public import Mathlib.Analysis.Convex.Mul

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter
open scoped Classical ENNReal Topology
namespace Paper3.FrozenFraction
open Paper3.FrozenShort Paper3.Lap Paper3.Interp Paper3.Thermo
variable {n : ℕ} {L : ℝ}
theorem signJoint_meas : Measurable (fun z : Loop × ℝ => sourceSign z.1 z.2) :=
  (measurable_of_countable pm).comp measurable_value

theorem sign_abs (w : Loop) (t : ℝ) : |sourceSign w t|=1 := by
  unfold sourceSign pm
  split <;> norm_num

theorem sign_test (t : ℝ) : B (fun w => sourceSign w t) :=
  B.of_bound (sourceSign_meas t) (fun w => (sign_abs w t).le)

def empSign (w : Paths n) (t : ℝ) := total (fun x => sourceSign x t) w / (n:ℝ)
def meanSign (ν : Measure Loop) (t : ℝ) := ∫ w, sourceSign w t ∂ν

theorem empSign_abs (w : Paths n) (t : ℝ) : |empSign w t|≤1 := by
  unfold empSign total
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  rcases Nat.eq_zero_or_pos n with hn|hn
  · simp [hn]
  rw [div_le_iff₀ (by positivity : (0:ℝ)<n)]
  exact (abs_sum_le_sum_abs _ _).trans_eq (by simp [sign_abs])

theorem meanSign_abs (ν : Measure Loop) [IsProbabilityMeasure ν] (t : ℝ) : |meanSign ν t|≤1 := by
  simpa only [meanSign,Real.norm_eq_abs,probReal_univ,mul_one] using norm_integral_le_of_norm_le_const
    (μ:=ν) (f:=fun w=>sourceSign w t) (C:=1)
    (ae_of_all _ (fun w=>by rw [Real.norm_eq_abs,sign_abs]))

theorem empSign_meas (w : Paths n) : Measurable (empSign w) :=
  (Finset.measurable_sum (f:=fun i t=>sourceSign (w i) t) _ (fun i _ => signJoint_meas.comp (f := fun t : ℝ => (w i, t)) (measurable_const.prodMk measurable_id))).div_const _

theorem meanSign_meas (ν : Measure Loop) [IsProbabilityMeasure ν] : Measurable (meanSign ν) :=
  signJoint_meas.stronglyMeasurable.integral_prod_left'.measurable


def pathR (L : ℝ) (p : ℕ) (w : Paths n) := ∫ t, empSign w t^p ∂clock L

theorem pathR_meas (L : ℝ) (p : ℕ) : Measurable (pathR (n:=n) L p) := by
  have hm : Measurable (fun z : Paths n × ℝ => empSign z.1 z.2) := by
    unfold empSign total
    exact (Finset.measurable_sum _ (fun i _=>signJoint_meas.comp
      (((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd))).div_const _
  exact (hm.pow_const p).stronglyMeasurable.integral_prod_right'.measurable

theorem power_int {Ω : Type} [MeasurableSpace Ω] (V : Measure Ω) [IsFiniteMeasure V]
    {f : Ω → ℝ} (hf : Measurable f) (hb : ∀ w, |f w|≤1) (p : ℕ) :
    Integrable (fun w=>f w^p) V := by
  have hh (w : Ω) : |f w^p|≤1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg (f w)) (hb w)
  exact (B.of_bound (hf.pow_const p) hh).int V

theorem power_tangent (p : ℕ) {x y : ℝ} (hx : 0≤x) (hy : 0≤y) :
    x^p+(p:ℝ)*x^(p-1)*(y-x)≤y^p := by
  have hc := convexOn_pow (𝕜:=ℝ) p
  rcases lt_trichotomy y x with h|h|h
  · have hz := hc.slope_le_of_hasDerivAt hy hx h (hasDerivAt_pow p x)
    rw [slope_def_field,div_le_iff₀ (sub_pos.mpr h)] at hz
    linarith
  · simp [h]
  · have hz := hc.le_slope_of_hasDerivAt hx hy h (hasDerivAt_pow p x)
    rw [slope_def_field,le_div_iff₀ (sub_pos.mpr h)] at hz
    linarith

theorem pathR_nonneg (p : ℕ) (w : Paths n) (hw : ∀ t, 0≤empSign w t) :
    0≤pathR L p w := integral_nonneg (fun t=>pow_nonneg (hw t) _)

theorem pathR_abs (L : ℝ) (p : ℕ) (w : Paths n) :
    |pathR L p w|≤(clock L).real Set.univ := by
  simpa only [pathR,Real.norm_eq_abs,mul_one,one_mul] using
    (norm_integral_le_of_norm_le_const (μ:=clock L) (f:=fun t=>empSign w t ^ p) (C:=1)
      (ae_of_all _ (fun t=>by rw [Real.norm_eq_abs,abs_pow]; exact pow_le_one₀ (abs_nonneg _) (empSign_abs w t))))

theorem meanSign_nonneg {μ : Measure Loop} [IsProbabilityMeasure μ] {E : Set (Paths n)}
    {h : Loop → ℝ} (a : Cond μ E h) (ht : ∀ w ∈ E, ∀ t, 0≤empSign w t) (t : ℝ) :
    0≤meanSign (changeLaw μ h) t := by
  have hn : (0:ℝ)<n := by exact_mod_cast a.size
  have hh := a.bound ((sign_test t).cm (-1)) (r:=0) (fun w hw=>by
    have hpos := (le_div_iff₀ hn).mp (ht w hw t)
    change 0*(n:ℝ)≤total (fun x=>sourceSign x t) w at hpos
    unfold total at hpos ⊢
    rw [← Finset.mul_sum]
    linarith)
  rw [integral_const_mul] at hh
  exact (show 0≤∫ w,sourceSign w t ∂changeLaw μ h by linarith)

theorem sourceR_nonneg {μ : Measure Loop} [IsProbabilityMeasure μ] {E : Set (Paths n)}
    {h : Loop → ℝ} (a : Cond μ E h) (ht : ∀ w ∈ E, ∀ t, 0≤empSign w t) (p : ℕ) :
    0≤sourceR L p (changeLaw μ h) :=
  integral_nonneg (fun t=>pow_nonneg (meanSign_nonneg a ht t) _)

/-- Conditional one-time magnetization uses the favorable one-sided
    convexity direction. Scalar R bins suffice; no second time grid. -/
theorem cond_sourceR_le {μ : Measure Loop} [IsProbabilityMeasure μ] {E : Set (Paths n)}
    {h : Loop → ℝ} (a : Cond μ E h) (ht : ∀ w ∈ E, ∀ t, 0≤empSign w t)
    {p : ℕ} (hp : 0<p) (b : ℝ) (hb : ∀ w ∈ E, pathR L p w ≤ b) :
    sourceR L p (changeLaw μ h) ≤ b := by
  let ν := changeLaw μ h
  have : IsProbabilityMeasure ν := a.den.prob
  let V := clock L
  let x := meanSign ν
  let R := sourceR L p ν
  let F (w : Loop) := ∫ t, x t^(p-1)*sourceSign w t ∂V
  have hP : (0:ℝ)<p := by positivity
  have hn : (0:ℝ)<n := by exact_mod_cast a.size
  have hxm : Measurable x := meanSign_meas ν
  have hx0 (t : ℝ) : 0≤x t := meanSign_nonneg a ht t
  have hxb (t : ℝ) : |x t|≤1 := meanSign_abs ν t
  have hpow (t : ℝ) : |x t^(p-1)|≤1 := by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hxb t)
  have hB : B (fun z : Loop × ℝ=>x z.2^(p-1)*sourceSign z.1 z.2) := by
    apply B.of_bound (((hxm.comp measurable_snd).pow_const _).mul signJoint_meas) (c:=1)
    rintro ⟨w,t⟩
    change |x t^(p-1)*sourceSign w t| ≤ 1
    rw [abs_mul,sign_abs,mul_one]
    exact hpow t
  have hF : B F := by
    apply B.of_bound hB.meas.stronglyMeasurable.integral_prod_right'.measurable (c:=V.real Set.univ)
    intro w
    simpa only [F,Real.norm_eq_abs,mul_one,one_mul] using
      (norm_integral_le_of_norm_le_const (μ:=V) (f:=fun t=>x t^(p-1)*sourceSign w t) (C:=1)
        (ae_of_all _ (fun t=>by rw [Real.norm_eq_abs,abs_mul,sign_abs,mul_one]; exact hpow t)))
  have heP : p-1+1=p := Nat.sub_add_cancel hp
  have hExp : (∫ w,F w ∂ν)=R := by
    have hi := hB.int (ν.prod V)
    unfold F R sourceR
    rw [← integral_prod _ hi,integral_prod_symm _ hi]
    simp_rw [integral_const_mul]
    congr 1
    funext t
    change x t^(p-1)*x t=x t^p
    rw [← pow_succ,heP]
  have htF (w : Paths n) : (∫ t, x t^(p-1)*empSign w t ∂V) = (total F w)/(n:ℝ) := by
    have hI (i : Fin n) : Integrable (fun t=>x t^(p-1)*sourceSign (w i) t) V :=
      (B.of_bound (hB.meas.comp (measurable_const.prodMk measurable_id)) (c:=1)
        (fun t=>by change |x t^(p-1)*sourceSign (w i) t| ≤ 1; rw [abs_mul,sign_abs,mul_one]; exact hpow t)).int V
    unfold empSign total
    simp_rw [← mul_div_assoc,Finset.mul_sum]
    rw [integral_div,integral_finsetSum _ (fun i _=>hI i)]
  have hI : Integrable (fun t=>x t^p) V := power_int V hxm hxb p
  have hwF (w : Paths n) (hw : w∈E) : total F w ≤ (n:ℝ)*((b+((p:ℝ)-1)*R)/p) := by
    have hz : Integrable (fun t=>x t^(p-1)*empSign w t) V :=
      (B.of_bound ((hxm.pow_const _).mul (empSign_meas w)) (c:=1) (fun t=>by
        change |x t^(p-1)*empSign w t| ≤ 1
        rw [abs_mul]; exact mul_le_one₀ (hpow t) (abs_nonneg _) (empSign_abs w t))).int V
    have hmf := integral_mono ((hI.const_mul (1-(p:ℝ))).add (hz.const_mul (p:ℝ)))
      (power_int V (empSign_meas w) (empSign_abs w) p) (fun t => by
        have hP := power_tangent p (hx0 t) (ht w hw t)
        have hxE : x t^(p-1)*x t=x t^p := by rw [← pow_succ,heP]
        simp only [Pi.add_apply]
        linear_combination hP + (p:ℝ)*hxE)
    simp only [Pi.add_apply] at hmf
    rw [integral_add (hI.const_mul _) (hz.const_mul _),integral_const_mul,integral_const_mul,htF w] at hmf
    change (1-(p:ℝ))*R+(p:ℝ)*(total F w/(n:ℝ))≤pathR L p w at hmf
    rw [← div_le_iff₀' hn,le_div_iff₀ hP]
    linarith [hb w hw]
  have hh := a.bound hF hwF
  change (∫ w,F w ∂ν) ≤ _ at hh
  rw [hExp,le_div_iff₀ hP] at hh
  linarith

#print axioms cond_sourceR_le
end Paper3.FrozenFraction

