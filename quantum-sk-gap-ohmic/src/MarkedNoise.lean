module
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import MarkedPosterior
public import Mathlib.Analysis.Calculus.ParametricIntegral


/-! Pair -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {n : ℕ}

abbrev Pair (n : ℕ) := Field n × Field n
def gaussian (n : ℕ) : Measure (Field n) :=
  volume.withDensity fun u => ENNReal.ofReal (white u)
def pairDensity (z : Pair n) := white z.1 * white z.2
def pairLaw (n : ℕ) : Measure (Pair n) :=
  volume.withDensity fun z => ENNReal.ofReal (pairDensity z)

theorem white_normal (n : ℕ) : Integrable (white (n:=n)) ∧ (∫ u : Field n, white u) = 1 := by
  simpa using white_mgf (0 : Field n)

theorem gaussian_prob (n : ℕ) : IsProbabilityMeasure (gaussian n) := by
  constructor
  rw [gaussian,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (white_normal n).1 (ae_of_all _ fun u => (white_pos u).le),
    (white_normal n).2,ENNReal.ofReal_one]

theorem pair_pos (z : Pair n) : 0 < pairDensity z := mul_pos (white_pos _) (white_pos _)

theorem pair_meas (n : ℕ) : Measurable (pairDensity (n:=n)) := by
  unfold pairDensity white gauss
  fun_prop

theorem pair_eval (f : Pair n → ℝ) :
    (∫ z, f z ∂pairLaw n) = ∫ z, pairDensity z * f z := by
  rw [pairLaw,integral_withDensity_eq_integral_toReal_smul (pair_meas n).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (pair_pos _).le,smul_eq_mul]

theorem pair_int (f : Pair n → ℝ) :
    Integrable f (pairLaw n) ↔ Integrable (fun z => pairDensity z * f z) := by
  have h := integrable_withDensity_iff_integrable_coe_smul₀ (g:=f)
    (μ:=(volume : Measure (Pair n))) (pair_meas n).real_toNNReal.aemeasurable
  simpa only [pairLaw,Real.coe_toNNReal _ (pair_pos _).le,ENNReal.coe_nnreal_eq,
    smul_eq_mul] using h

theorem gaussian_eval (f : Field n → ℝ) :
    (∫ z, f z ∂gaussian n) = ∫ z, white z * f z := by
  have h : Measurable (white (n:=n)) := by unfold white gauss; fun_prop
  rw [gaussian,integral_withDensity_eq_integral_toReal_smul h.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (white_pos _).le,smul_eq_mul]

theorem pair_indep (f g : Field n → ℝ) :
    (∫ z, f z.1 * g z.2 ∂pairLaw n) =
      (∫ x, f x ∂gaussian n) * ∫ y, g y ∂gaussian n := by
  rw [pair_eval,gaussian_eval,gaussian_eval,
    ← integral_prod_mul (fun x => white x * f x) (fun y => white y * g y)]
  apply integral_congr_ae
  filter_upwards with z
  unfold pairDensity
  ring

theorem pair_prob (n : ℕ) : IsProbabilityMeasure (pairLaw n) := by
  have h := (white_normal n).1
  have i : Integrable (pairDensity (n:=n)) := h.mul_prod h
  constructor
  rw [pairLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ fun z => (pair_pos z).le)]
  unfold pairDensity
  rw [Measure.volume_eq_prod,integral_prod_mul,(white_normal n).2,one_mul,ENNReal.ofReal_one]

end Marked
end
end

/-! Rotation -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {n : ℕ}

open Real
def mix (θ : ℝ) (z : Pair n) : Field n := fun i => sin θ*z.1 i + cos θ*z.2 i
def speed (θ : ℝ) (z : Pair n) : Field n := fun i => cos θ*z.1 i - sin θ*z.2 i

def move (θ t : ℝ) (i : Fin (n+1)) : Pair n :=
  (Pi.single i (t*cos θ), Pi.single i (-t*sin θ))

theorem mix_fixed (θ t : ℝ) (i : Fin (n+1)) (z : Pair n) :
    mix θ (z + move θ t i) = mix θ z := by
  ext j
  by_cases h : j = i <;> simp [mix,move,h]
  ring

theorem white_change (x : Field n) (i : Fin (n+1)) (r : ℝ) :
    white (x - Pi.single i r) = white x * exp (r * x i - r^2/2) := by
  have h (k : Fin (n+1)) : gauss ((x - Pi.single i r : Field n) k) =
      gauss (x k) * if k = i then exp (r * x i - r^2/2) else 1 := by
    by_cases e : k = i
    · subst k
      simp only [Pi.sub_apply,Pi.single_eq_same,if_true,gauss,div_mul_eq_mul_div,
        ← exp_add]
      ring_nf
    · simp [e]
  simp_rw [white,h,prod_mul_distrib]
  simp

theorem density_change (θ t : ℝ) (i : Fin (n+1)) (z : Pair n) :
    pairDensity (z - move θ t i) = pairDensity z * exp (t*speed θ z i - t^2/2) := by
  simp only [move,pairDensity,Prod.fst_sub,Prod.snd_sub,white_change,speed]
  rw [mul_mul_mul_comm,← exp_add]
  congr 2
  linear_combination -t^2/2 * sin_sq_add_cos_sq θ

theorem gaussian_shift (θ t : ℝ) (i : Fin (n+1)) (f : Pair n → ℝ) :
    (∫ z, f (z + move θ t i) ∂pairLaw n) =
    ∫ z, f z * exp (t*speed θ z i - t^2/2) ∂pairLaw n := by
  have : (volume : Measure (Pair n)).IsAddRightInvariant := by rw [Measure.volume_eq_prod]; infer_instance
  rw [pair_eval,pair_eval]
  rw [← integral_sub_right_eq_self (fun z => pairDensity z * f (z + move θ t i)) (move θ t i)]
  apply integral_congr_ae
  filter_upwards with z
  rw [density_change,sub_add_cancel]
  ring

theorem speed_exp (θ t : ℝ) (i : Fin (n+1)) :
    Integrable (fun z => exp (t*speed θ z i)) (pairLaw n) := by
  apply (pair_int _).mpr
  have : (volume : Measure (Pair n)).IsAddRightInvariant := by rw [Measure.volume_eq_prod]; infer_instance
  have u := (white_normal n).1
  have l : Integrable (pairDensity (n:=n)) := u.mul_prod u
  apply ((l.comp_sub_right (move θ t i)).mul_const (exp (t^2/2))).congr
  filter_upwards with z
  simp only [density_change,mul_assoc,← exp_add,sub_add_cancel]

theorem speed_big (θ : ℝ) (i : Fin (n+1)) :
    Integrable (fun z => exp (2*|speed θ z i|)) (pairLaw n) := by
  apply ((speed_exp θ 2 i).add (speed_exp θ (-2) i)).mono'
    (by unfold speed; fun_prop)
  filter_upwards with z
  simp only [Pi.add_apply,norm_of_nonneg (exp_pos _).le]
  rcases le_total 0 (speed θ z i) with h|h
  · rw [abs_of_nonneg h]
    exact le_add_of_nonneg_right (exp_pos _).le
  rw [abs_of_nonpos h,mul_neg,neg_mul]
  exact le_add_of_nonneg_left (exp_pos _).le

end Marked
end
end

/-! Translation -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {n : ℕ}

open Real
theorem score_limit (w t : ℝ) (h : |t| ≤ 1) :
    |exp (t*w-t^2/2)*(w-t)| ≤ exp (2*|w|) := by
  have l := (le_abs_self (t*w)).trans ((abs_mul t w).le.trans
      (mul_le_of_le_one_left (abs_nonneg _) h))
  have u : t*w-t^2/2 ≤ |w| := by linarith [sq_nonneg t]
  have r := (abs_sub w t).trans ((add_le_add_right h |w|).trans (add_one_le_exp |w|))
  rw [abs_mul, abs_of_pos (exp_pos _),two_mul,exp_add]
  exact mul_le_mul (exp_le_exp.mpr u) r (abs_nonneg _) (exp_pos _).le

theorem score_deriv (w t : ℝ) :
    HasDerivAt (fun x => exp (x*w-x^2/2)) (exp (t*w-t^2/2)*(w-t)) t := by
  convert! (((hasDerivAt_id t).mul_const w).fun_sub
    (((hasDerivAt_id t).pow 2).div_const 2)).exp using 1
  simp

theorem tilt_derivative (θ : ℝ) (i : Fin (n+1)) {f : Pair n → ℝ}
    (m : Measurable f) {C : ℝ} (b : ∀ z, |f z| ≤ C) :
    Integrable (fun z => f z * speed θ z i) (pairLaw n) ∧
    HasDerivAt (fun t => ∫ z, f (z + move θ t i) ∂pairLaw n)
      (∫ z, f z * speed θ z i ∂pairLaw n) 0 := by
  have := pair_prob n
  let F (t : ℝ) (z : Pair n) := f z * exp (t * speed θ z i - t^2/2)
  let D (t : ℝ) (z : Pair n) :=
    f z * (exp (t * speed θ z i - t^2/2) * (speed θ z i - t))
  have h : ∀ᶠ t in 𝓝 (0:ℝ), AEStronglyMeasurable (F t) (pairLaw n) :=
    Eventually.of_forall fun t => by unfold F speed; fun_prop
  have z0 : F 0 = f := by ext; simp [F]
  have z1 : D 0 = fun z => f z * speed θ z i := by ext; simp [D]
  have l : Integrable (F 0) (pairLaw n) := by
    rw [z0]
    exact (integrable_const C).mono' m.aestronglyMeasurable (ae_of_all _ fun z =>
      (Real.norm_eq_abs _).le.trans (b z))
  have t := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F':=D) (Icc_mem_nhds (by norm_num : (-1:ℝ) < 0) (by norm_num : (0:ℝ) < 1))
    h l (by unfold D speed; fun_prop)
    (ae_of_all _ (fun z t ht => by
      rw [Real.norm_eq_abs]
      dsimp only [D]
      rw [abs_mul]
      exact mul_le_mul (b z) (score_limit _ t (abs_le.mpr ht)) (abs_nonneg _)
        ((abs_nonneg _).trans (b z))))
    ((speed_big θ i).const_mul C)
    (ae_of_all _ (fun z t _ => (score_deriv _ t).const_mul (f z)))
  rw [z1] at t
  simp_rw [gaussian_shift]
  exact t

end Marked
end
end

/-! Jet -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {n : ℕ}

open Real
/-- Bounded differentiable test with bounded, measurable coordinate derivatives.
The differential is specified on arbitrary differentiable curves. -/
structure Jet (n : ℕ) where
  f : Field n → ℝ
  grad : Field n → Field n
  C : ℝ
  pos : 0 ≤ C
  meas : Measurable f
  dm : ∀ i, Measurable (fun x => grad x i)
  bound : ∀ x, |f x| ≤ C
  dbound : ∀ x i, |grad x i| ≤ C
  chain : ∀ {v : ℝ → Field n} {v' : Field n} {t : ℝ}, HasDerivAt v v' t →
    HasDerivAt (fun r => f (v r)) (∑ i, grad (v t) i * v' i) t

theorem mix_diff (z : Pair n) (θ : ℝ) :
    HasDerivAt (fun t => mix t z) (speed θ z) θ := by
  apply hasDerivAt_pi.mpr
  intro i
  simpa only [mix,speed,neg_mul,sub_eq_add_neg] using
    (((hasDerivAt_sin θ).mul_const (z.1 i)).fun_add ((hasDerivAt_cos θ).mul_const (z.2 i)))

theorem move_diff (z : Pair n) (θ t : ℝ) (i : Fin (n+1)) :
    HasDerivAt (fun r => (z+move θ r i).1) (Pi.single i (cos θ)) t := by
  apply hasDerivAt_pi.mpr
  intro j
  by_cases e : j = i
  · subst j
    simpa [move] using (((hasDerivAt_id t).mul_const (cos θ)).const_add (z.1 i))
  · simp [move,e,hasDerivAt_const]

theorem jet_move (f : Jet n) (z : Pair n) (θ t : ℝ) (i : Fin (n+1)) :
    HasDerivAt (fun r => f.f (z + move θ r i).1) (f.grad (z + move θ t i).1 i * cos θ) t := by
  simpa [Pi.single_apply] using f.chain (move_diff z θ t i)

theorem mix_meas (θ : ℝ) : Measurable (mix (n:=n) θ) :=
  Measurable.of_eval fun _ => by unfold mix; fun_prop

theorem step_meas (θ t : ℝ) (i : Fin (n+1)) :
    Measurable (fun z : Pair n => (z+move θ t i).1) := by fun_prop

theorem jet_ibp (f g : Jet n) (θ : ℝ) (i : Fin (n+1)) :
    Integrable (fun z => f.f z.1 * g.grad (mix θ z) i * speed θ z i) (pairLaw n) ∧
    (∫ z, f.f z.1 * g.grad (mix θ z) i * speed θ z i ∂pairLaw n) =
      ∫ z, f.grad z.1 i * cos θ * g.grad (mix θ z) i ∂pairLaw n := by
  have := pair_prob n
  have l := (g.dm i).comp (mix_meas θ)
  let F (t : ℝ) (z : Pair n) := f.f (z + move θ t i).1 * g.grad (mix θ z) i
  let D (t : ℝ) (z : Pair n) := f.grad (z + move θ t i).1 i * cos θ * g.grad (mix θ z) i
  have m (t) : Measurable (F t) := (f.meas.comp (step_meas θ t i)).mul l
  have b (t) (z : Pair n) : |F t z| ≤ f.C * g.C := by
    unfold F
    rw [abs_mul]
    exact mul_le_mul (f.bound _) (g.dbound _ _) (abs_nonneg _) f.pos
  have b' (t) (z : Pair n) : ‖D t z‖ ≤ f.C * g.C := by
    unfold D
    rw [Real.norm_eq_abs,abs_mul,abs_mul]
    exact mul_le_mul ((mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one θ)).trans
      (f.dbound _ _)) (g.dbound _ _) (abs_nonneg _) f.pos
  have r := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=pairLaw n) (F:=F) (F':=D)
    (s:=Set.univ) (x₀:=(0:ℝ)) univ_mem
    (Eventually.of_forall fun t => (m t).aestronglyMeasurable)
    ((integrable_const (f.C*g.C)).mono' (m 0).aestronglyMeasurable
      (ae_of_all _ fun z => (Real.norm_eq_abs _).le.trans (b 0 z)))
    ((((f.dm i).comp (step_meas θ 0 i)).mul measurable_const).mul l).aestronglyMeasurable
    (ae_of_all _ (fun z t _ => b' t z)) (integrable_const (f.C*g.C))
    (ae_of_all _ (fun z t _ => (jet_move f z θ t i).mul_const _))
  have q := tilt_derivative θ i (f:=fun z => f.f z.1 * g.grad (mix θ z) i)
    ((f.meas.comp measurable_fst).mul l)
    (C:=f.C*g.C) (fun z => by
      rw [abs_mul]; exact mul_le_mul (f.bound _) (g.dbound _ _) (abs_nonneg _) f.pos)
  refine ⟨q.1,?_⟩
  have e := q.2
  simp only [mix_fixed] at e
  have t := e.unique r.2
  simpa [D,move] using t

end Marked
end
end

/-! Price -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {n : ℕ}

open Real

theorem speed_integrable (θ : ℝ) (i : Fin (n+1)) :
    Integrable (fun z => |speed θ z i|) (pairLaw n) := by
  apply (speed_big θ i).mono' (by unfold speed; fun_prop)
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_abs]
  exact (show |speed θ z i| ≤ 2 * |speed θ z i| + 1 by linarith [abs_nonneg (speed θ z i)]).trans
    (add_one_le_exp _)

theorem coordinate_sum (i : Fin (n+1)) :
    Integrable (fun z => |z.1 i| + |z.2 i|) (pairLaw n) := by
  simpa [speed,Pi.add_def] using (speed_integrable 0 i).add (speed_integrable (π/2) i)

def interpolate (f g : Jet n) (θ : ℝ) :=
  ∫ z, f.f z.1 * g.f (mix θ z) ∂pairLaw n
def paired (f g : Jet n) (x y : Field n) := ∑ i, f.grad x i * g.grad y i

theorem angle_deriv (f g : Jet n) (θ : ℝ) :
    HasDerivAt (interpolate f g)
      (∫ z, ∑ i, f.f z.1 * g.grad (mix θ z) i * speed θ z i ∂pairLaw n) θ := by
  have := pair_prob n
  let F (t : ℝ) (z : Pair n) := f.f z.1 * g.f (mix t z)
  let D (t : ℝ) (z : Pair n) := ∑ i, f.f z.1 * g.grad (mix t z) i * speed t z i
  let B (z : Pair n) := ∑ i, (f.C*g.C) * (|z.1 i| + |z.2 i|)
  have h (t) : Measurable (F t) := (f.meas.comp measurable_fst).mul (g.meas.comp (mix_meas t))
  have d : Measurable (D θ) := by
    apply Finset.measurable_fun_sum
    intro i _
    exact ((f.meas.comp measurable_fst).mul ((g.dm i).comp (mix_meas _))).mul
      (by unfold speed; fun_prop)
  have h0 : Integrable (F θ) (pairLaw n) := by
    apply (integrable_const (f.C*g.C)).mono' (h θ).aestronglyMeasurable
    filter_upwards with z
    unfold F
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (f.bound _) (g.bound _) (abs_nonneg _) f.pos
  have b : Integrable B (pairLaw n) :=
    integrable_finsetSum _ (fun i _ => (coordinate_sum i).const_mul _)
  have hb (t : ℝ) (z : Pair n) : ‖D t z‖ ≤ B z := by
    unfold D B
    rw [Real.norm_eq_abs]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul,abs_mul]
    apply mul_le_mul (mul_le_mul (f.bound _) (g.dbound _ _) (abs_nonneg _) f.pos) _
      (abs_nonneg _) (mul_nonneg f.pos g.pos)
    unfold speed
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _))
      (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=D)
    (μ:=pairLaw n) (s:=Set.univ) (x₀:=θ) univ_mem
    (Eventually.of_forall fun t => (h t).aestronglyMeasurable)
    h0 d.aestronglyMeasurable (ae_of_all _ fun z t _ => hb t z) b ?_).2
  filter_upwards with z
  intro t _
  unfold D
  simp only [mul_assoc,← mul_sum]
  exact (g.chain (mix_diff z t)).const_mul _

theorem price (f g : Jet n) (θ : ℝ) :
    HasDerivAt (interpolate f g)
      (cos θ * ∫ z, paired f g z.1 (mix θ z) ∂pairLaw n) θ := by
  have := pair_prob n
  have t (i) := jet_ibp f g θ i
  have u (i : Fin (n+1)) :
      Integrable (fun z => f.grad z.1 i * g.grad (mix θ z) i) (pairLaw n) := by
    apply (integrable_const (f.C*g.C)).mono'
      (((f.dm i).comp measurable_fst).mul ((g.dm i).comp (mix_meas _))).aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_eq_abs,Pi.mul_apply,abs_mul]
    exact mul_le_mul (f.dbound _ _) (g.dbound _ _) (abs_nonneg _) f.pos
  convert! angle_deriv f g θ using 1
  unfold paired
  rw [integral_finsetSum _ (fun i _ => u i),mul_sum,integral_finsetSum _ (fun i _ => (t i).1)]
  apply sum_congr rfl
  intro i _
  rw [(t i).2,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun _ => by ring)

end Marked
end
end

/-! GaussianCov -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {n : ℕ}

open Real

theorem angle_bound {f r : ℝ → ℝ} {B : ℝ}
    (h : ∀ t, HasDerivAt f (cos t * r t) t) (b : ∀ t, r t ≤ B) :
    f (π/2) - f 0 ≤ B := by
  let H := fun t => B*sin t - f t
  have e (t) : HasDerivAt H (B*cos t - cos t*r t) t :=
    ((hasDerivAt_sin t).const_mul B).fun_sub (h t)
  have c : Differentiable ℝ H := fun t => (e t).differentiableAt
  have p : 0 < π/2 := by positivity
  have m : MonotoneOn H (Set.Icc 0 (π/2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) c.continuous.continuousOn c.differentiableOn
    intro t l
    obtain ⟨u,v⟩ := interior_subset l
    rw [(e t).deriv,mul_comm B,← mul_sub]
    exact mul_nonneg (cos_nonneg_of_mem_Icc ⟨(neg_nonpos.mpr p.le).trans u,v⟩)
      (sub_nonneg.mpr (b t))
  have d := m (left_mem_Icc.mpr p.le) (right_mem_Icc.mpr p.le) p.le
  simp [H] at d
  linarith

theorem endpoints (f g : Jet n) :
    interpolate f g 0 = (∫ x, f.f x ∂gaussian n)*(∫ y, g.f y ∂gaussian n) ∧
    interpolate f g (π/2) = ∫ x, f.f x * g.f x ∂gaussian n := by
  have := gaussian_prob n
  have a (z : Pair n) : mix 0 z = z.2 := by ext; simp [mix]
  have b (z : Pair n) : mix (π/2) z = z.1 := by ext; simp [mix]
  constructor
  · simp_rw [interpolate,a]
    exact pair_indep _ _
  · simp_rw [interpolate,b]
    simpa using pair_indep (fun x => f.f x * g.f x) (fun _ => 1)

theorem gaussian_cov (f g : Jet n) {B : ℝ} (d : ∀ x y, |paired f g x y| ≤ B) :
    |(∫ x, f.f x * g.f x ∂gaussian n) -
      (∫ x, f.f x ∂gaussian n)*(∫ y, g.f y ∂gaussian n)| ≤ B := by
  have := pair_prob n
  let r := fun θ => ∫ z, paired f g z.1 (mix θ z) ∂pairLaw n
  have b (t : ℝ) : |r t| ≤ B := by
    have q := norm_integral_le_of_norm_le_const (μ:=pairLaw n)
      (f:=fun z => paired f g z.1 (mix t z))
      (ae_of_all _ fun z => (Real.norm_eq_abs _).le.trans (d _ _))
    simpa [Real.norm_eq_abs,r] using q
  obtain ⟨l,u⟩ := endpoints f g
  rw [← l,← u,abs_le]
  refine ⟨?_,angle_bound (price f g) (fun t => (abs_le.mp (b t)).2)⟩
  have t (θ) : HasDerivAt (fun y => -interpolate f g y) (cos θ * -r θ) θ := by
    rw [mul_neg]
    exact (price f g θ).neg
  have q := angle_bound t (B:=B) (r:=fun θ => -r θ) (fun θ => by
    linarith [(abs_le.mp (b θ)).1])
  linarith

end Marked
end
end

/-! Entries -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B C D E K : Matrix ι ι ℝ} {d : ℝ}

def nn (A : Matrix ι ι ℝ) := ∀ i j, 0 ≤ A i j
def below (A B : Matrix ι ι ℝ) := ∀ i j, A i j ≤ B i j

omit [DecidableEq ι] in
theorem mat_nonneg (a : nn A) (b : nn B) : nn (A*B) := by
  intro i j
  rw [mul_apply]
  exact sum_nonneg fun _ _ => mul_nonneg (a _ _) (b _ _)

omit [DecidableEq ι] in
theorem mat_left (a : nn A) (b : below B C) : below (A*B) (A*C) := by
  intro i j
  rw [mul_apply,mul_apply]
  exact sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (b _ _) (a _ _)

omit [DecidableEq ι] in
theorem mat_right (a : below A B) (b : nn C) : below (A*C) (B*C) := by
  intro i j
  rw [mul_apply,mul_apply]
  exact sum_le_sum fun _ _ => mul_le_mul_of_nonneg_right (a _ _) (b _ _)

theorem id_nn (ι : Type) [DecidableEq ι] : nn (1 : Matrix ι ι ℝ) := by
  intro i j
  simp only [one_apply]
  split <;> simp

theorem power_nn (a : nn A) (n : ℕ) : nn (A^n) := by
  induction n with
  | zero => rw [pow_zero]; exact id_nn ι
  | succ n ih => rw [pow_succ]; exact mat_nonneg ih a

def evolve (A : Matrix ι ι ℝ) (d : ℝ) := (1-d) • (1 : Matrix ι ι ℝ) + d • A

omit [Fintype ι] in
theorem evolve_nn (a : nn A) (h : d ∈ Set.Icc (0:ℝ) 1) : nn (evolve A d) := by
  intro i j
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr h.2) (id_nn ι i j))
    (mul_nonneg h.1 (a i j))

omit [Fintype ι] in
theorem evolve_le (a : below A B) (h : 0 ≤ d) : below (evolve A d) (evolve B d) := by
  intro i j
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (a i j) h)

theorem flow_dom (k : nn K) (c : nn C) (u : below C E) (h : d ∈ Set.Icc (0:ℝ) 1)
    {n : ℕ} (a : nn A) (l : below A (evolve (K*E) d ^ n)) :
    nn (evolve (K*C) d * A) ∧
    below (evolve (K*C) d * A) (evolve (K*E) d ^ (n+1)) := by
  have p := evolve_nn (mat_nonneg k c) h
  have e : nn E := fun i j => (c i j).trans (u i j)
  rw [pow_succ']
  exact ⟨mat_nonneg p a,fun i j => (mat_left p l i j).trans
    (mat_right (evolve_le (mat_left k u) h.1)
      (power_nn (evolve_nn (mat_nonneg k e) h) n) i j)⟩

end Marked
end
end

/-! Towers -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B C D E K : Matrix ι ι ℝ} {d : ℝ}

def tower (A K : Matrix ι ι ℝ) (n : ℕ) := ∑ m ∈ range n, A^m*K
def cutKernel (A K : Matrix ι ι ℝ) (n : ℕ) :=
  ∑ m ∈ range n, ((m:ℝ)+1) • (A^m*K)

theorem tower_succ (A K : Matrix ι ι ℝ) (n : ℕ) :
    tower A K (n+1) = K + A*tower A K n := by
  unfold tower
  rw [sum_range_succ',Matrix.mul_sum,pow_zero,one_mul,add_comm]
  simp only [pow_succ',mul_assoc]

theorem tower_diff (A K : Matrix ι ι ℝ) (n : ℕ) :
    tower A K (n+1) = tower A K n + A^n*K := sum_range_succ _ _

theorem tower_nn (a : nn A) (k : nn K) (n : ℕ) : nn (tower A K n) := by
  intro i j
  rw [tower,Matrix.sum_apply]
  exact sum_nonneg fun m _ => mat_nonneg (power_nn a m) k i j

theorem cut_step (A K : Matrix ι ι ℝ) (n : ℕ) :
    cutKernel A K (n+1) = tower A K (n+1) + A*cutKernel A K n := by
  unfold cutKernel tower
  rw [sum_range_succ',sum_range_succ',Matrix.mul_sum,add_right_comm,← sum_add_distrib]
  simp only [Nat.cast_zero,zero_add,one_smul,add_left_inj]
  apply sum_congr rfl
  intro j _
  rw [Nat.cast_succ,add_smul,one_smul,pow_succ',mul_assoc,Matrix.mul_smul,add_comm]

theorem cut_mono (a : nn A) (k : nn K) {m n : ℕ} (h : m ≤ n) :
    below (cutKernel A K m) (cutKernel A K n) := by
  intro i j
  rw [cutKernel,cutKernel,Matrix.sum_apply,Matrix.sum_apply]
  apply sum_le_sum_of_subset_of_nonneg (range_mono h)
  intro l _ _
  exact mul_nonneg (by positivity : 0 ≤ (l:ℝ)+1) (mat_nonneg (power_nn a l) k i j)

theorem tower_cut (a : nn A) (k : nn K) (n : ℕ) :
    below (tower A K n) (cutKernel A K n) := by
  intro i j
  rw [tower,cutKernel,Matrix.sum_apply,Matrix.sum_apply]
  apply sum_le_sum
  intro l _
  exact le_mul_of_one_le_left (mat_nonneg (power_nn a l) k i j)
    (by simp : 1 ≤ (l:ℝ)+1)

end Marked
end
end

/-! Euler -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B C D E K : Matrix ι ι ℝ} {d : ℝ}

theorem euler_tower (a : nn A) (k : nn K) (h : d ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    below (d • tower (evolve A d) K n) (tower A K n) := by
  induction n with
  | zero => intro i j; simp [tower]
  | succ n ih =>
    rw [tower_succ,smul_add,← Matrix.mul_smul]
    intro i j
    apply le_trans (add_le_add le_rfl (mat_left (evolve_nn a h) ih i j))
    have l := mat_nonneg (power_nn a n) k i j
    have q := congrArg (fun X : Matrix ι ι ℝ => X i j) (tower_succ A K n)
    have r := congrArg (fun X : Matrix ι ι ℝ => X i j) (tower_diff A K n)
    simp only [Matrix.add_apply] at q r
    simp only [evolve,add_mul,Matrix.smul_mul,one_mul,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    linarith [congrArg (d * ·) q,congrArg ((1-d) * ·) r, mul_nonneg (sub_nonneg.mpr h.2) l]

theorem lag_step (a : nn A) (k : nn K) (h : d ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    below (evolve A d * cutKernel A K n) (cutKernel A K (n+1)) := by
  intro i j
  have t := cut_mono a k (Nat.le_succ n) i j
  have u : (A * cutKernel A K n) i j ≤ cutKernel A K (n+1) i j := by
    rw [cut_step,Matrix.add_apply]
    exact le_add_of_nonneg_left (tower_nn a k _ _ _)
  simp only [evolve,add_mul,Matrix.smul_mul,one_mul,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left t (sub_nonneg.mpr h.2),mul_le_mul_of_nonneg_left u h.1]

theorem lag_tower (a : nn A) (k : nn K) (h : d ∈ Set.Icc (0:ℝ) 1) (v n : ℕ) :
    below (evolve A d ^ v * (d • tower (evolve A d) K n)) (cutKernel A K (n+v)) := by
  induction v with
  | zero =>
    rw [pow_zero,one_mul]
    exact fun i j => (euler_tower a k h n i j).trans (tower_cut a k n i j)
  | succ v ih =>
    rw [pow_succ',mul_assoc]
    exact fun i j => (mat_left (evolve_nn a h) ih i j).trans (lag_step a k h _ i j)

theorem intertwine (k : Kᵀ = K) (e : Eᵀ = E) (d : ℝ) (n : ℕ) :
    evolve (K*E) d ^ n * K = K * (evolve (K*E) d ^ n)ᵀ := by
  have l : evolve (K*E) d * K = K * (evolve (K*E) d)ᵀ := by
    simp only [evolve,transpose_add,transpose_smul,transpose_one,transpose_mul,e,k,
      mul_add,add_mul,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,mul_assoc]
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,mul_assoc,l,← mul_assoc,ih,transpose_mul,mul_assoc,transpose_pow,← pow_succ,← pow_succ']

end Marked
end
end

/-! NoiseKernel -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B C D E K : Matrix ι ι ℝ} {d : ℝ}

def common (D K : Matrix ι ι ℝ) (v n : ℕ) :=
  ∑ m ∈ range n, D^(v+m)*K*(D^m)ᵀ

theorem times_two (D K : Matrix ι ι ℝ) (n : ℕ) :
    tower D K (2*n) = ∑ m ∈ range n, (D^(2*m)*K + D * (D^(2*m)*K)) := by
  induction n with
  | zero => simp [tower]
  | succ n ih =>
    rw [Nat.mul_succ,tower_diff,tower_diff,ih,sum_range_succ,pow_succ' D (2*n),mul_assoc,add_assoc]

theorem diagonal_terms (k : Kᵀ = K) (e : Eᵀ = E) (d : ℝ) (v n : ℕ) :
    common (evolve (K*E) d) K v n =
      evolve (K*E) d ^ v * ∑ m ∈ range n, evolve (K*E) d ^ (2*m) * K := by
  rw [common,Matrix.mul_sum]
  apply sum_congr rfl
  intro m _
  rw [mul_assoc,← intertwine k e,← mul_assoc,← pow_add,add_assoc,two_mul,pow_add _ v,mul_assoc]

theorem pair_tower (a : nn A) (k : nn K) (h : d ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    below ((2-d) • ∑ m ∈ range n, (evolve A d)^(2*m)*K)
      (tower (evolve A d) K (2*n)) := by
  rw [times_two,Finset.smul_sum]
  intro i j
  rw [Matrix.sum_apply,Matrix.sum_apply]
  apply sum_le_sum
  intro m _
  have r (X : Matrix ι ι ℝ) (b : nn X) : ((2-d) • X) i j ≤ (X + evolve A d * X) i j := by
    simp only [evolve,add_mul,Matrix.smul_mul,one_mul,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    linarith [mul_nonneg h.1 (mat_nonneg a b i j)]
  exact r _ (mat_nonneg (power_nn (evolve_nn a h) _) k)

theorem common_noise (a : nn K) (b : nn E) (k : Kᵀ = K) (e : Eᵀ = E)
    (h : d ∈ Set.Icc (0:ℝ) 1) (v n : ℕ) :
    below ((d*(2-d)) • common (evolve (K*E) d) K v n)
      (cutKernel (K*E) K (2*n+v)) := by
  rw [diagonal_terms k e,← smul_smul,← Matrix.mul_smul,← Matrix.mul_smul]
  have u := mat_nonneg a b
  intro i j
  apply le_trans _ (lag_tower u a h v (2*n) i j)
  apply mat_left (power_nn (evolve_nn u h) v) _ i j
  exact fun r t => mul_le_mul_of_nonneg_left (pair_tower u a h n r t) h.1

theorem euler_noise (a : nn K) (b : nn E) (k : Kᵀ = K) (e : Eᵀ = E)
    (h : d ∈ Set.Icc (0:ℝ) 1) (v n : ℕ) :
    below ((2*d) • common (evolve (K*E) d) K v n)
      ((1+d) • cutKernel (K*E) K (2*n+v)) := by
  have p := evolve_nn (mat_nonneg a b) h
  have c : nn (common (evolve (K*E) d) K v n) := by
    intro i j
    rw [common,Matrix.sum_apply]
    exact sum_nonneg fun m _ => mat_nonneg (mat_nonneg (power_nn p _) a)
      (show nn ((evolve (K*E) d ^ m)ᵀ) from fun r t => power_nn p _ t r) i j
  intro i j
  have q := common_noise a b k e h v n i j
  simp only [Matrix.smul_apply,smul_eq_mul] at q ⊢
  apply le_trans _ (mul_le_mul_of_nonneg_left q (by linarith [h.1] : 0 ≤ 1+d))
  rw [← mul_assoc (1+d)]
  apply mul_le_mul_of_nonneg_right _ (c i j)
  nlinarith [mul_nonneg (sq_nonneg d) (sub_nonneg.mpr h.2)]

end Marked
end
end

/-! Overlap -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B C D E K : Matrix ι ι ℝ} {d : ℝ}

def influence (D : Matrix ι ι ℝ) (t l : ℕ) :=
  if l < t then D^(t-1-l) else 0
def jointPast (D K : Matrix ι ι ℝ) (L t s : ℕ) :=
  ∑ l ∈ range L, influence D t l * K * (influence D s l)ᵀ

theorem transpose_powers (k : Kᵀ = K) (e : Eᵀ = E) (d : ℝ) (r s : ℕ) :
    evolve (K*E) d ^ r * K * (evolve (K*E) d ^ s)ᵀ =
    evolve (K*E) d ^ s * K * (evolve (K*E) d ^ r)ᵀ := by
  rw [mul_assoc,← intertwine k e,← mul_assoc,← pow_add]
  rw [mul_assoc (_ ^ s),← intertwine k e,← mul_assoc,← pow_add,add_comm r]

theorem past_ordered (D K : Matrix ι ι ℝ) {L t s : ℕ} (h : s ≤ t) (l : t ≤ L) :
    jointPast D K L t s = common D K (t-s) s := by
  rw [jointPast,common,← sum_range_reflect _ s]
  rw [← sum_subset (range_mono (h.trans l)) (by
    intro j _ u
    simp only [Finset.mem_range] at u
    simp [influence,u])]
  apply sum_congr rfl
  intro i hi
  have w := mem_range.mp hi
  simp only [influence,if_pos w,if_pos (w.trans_le h),show t-1-i = t-s+(s-1-i) by omega]

theorem past_bound (a : nn K) (b : nn E) (k : Kᵀ = K) (e : Eᵀ = E)
    (h : d ∈ Set.Icc (0:ℝ) 1) {L t s : ℕ} (l : t ≤ L) (r : s ≤ L) :
    below ((2*d) • jointPast (evolve (K*E) d) K L t s)
      ((1+d) • cutKernel (K*E) K (2*L)) := by
  wlog u : s ≤ t generalizing t s
  · have q : jointPast (evolve (K*E) d) K L t s = jointPast (evolve (K*E) d) K L s t := by
      unfold jointPast
      apply sum_congr rfl
      intro i _
      unfold influence
      split <;> split <;> try simp only [transpose_zero,mul_zero,zero_mul]
      exact transpose_powers k e d _ _
    rw [q]
    exact this r l (le_of_not_ge u)
  rw [past_ordered _ _ u l]
  intro i j
  apply (euler_noise a b k e h (t-s) s i j).trans
  exact mul_le_mul_of_nonneg_left (cut_mono (mat_nonneg a b) a (by omega) i j)
    (by linarith [h.1] : 0 ≤ 1+d)

end Marked
end
end

/-! Contract -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B C D E K : Matrix ι ι ℝ} {d : ℝ}

omit [DecidableEq ι] in
theorem pull_pair (W : Matrix ι ι ℝ) (a b : ι → ℝ) :
    dotProduct (Wᵀ.mulVec a) (Wᵀ.mulVec b) =
    dotProduct a ((W*Wᵀ).mulVec b) := by
  rw [← mulVec_mulVec,dotProduct_mulVec a W,← mulVec_transpose]

omit [DecidableEq ι] in
theorem pairing_abs (p : nn A) {a b u v : ι → ℝ} (l : ∀ i, |a i| ≤ u i) (r : ∀ i, |b i| ≤ v i) :
    |dotProduct a (A.mulVec b)| ≤ dotProduct u (A.mulVec v) := by
  simp only [dotProduct,mulVec,Finset.mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j _
  rw [abs_mul,abs_mul,abs_of_nonneg (p _ _)]
  exact mul_le_mul (l i) (mul_le_mul_of_nonneg_left (r j) (p i j))
    (mul_nonneg (p _ _) (abs_nonneg _)) ((abs_nonneg _).trans (l i))

omit [DecidableEq ι] in
theorem pairing_mono (e : below A B) {u v : ι → ℝ} (l : ∀ i, 0 ≤ u i) (r : ∀ i, 0 ≤ v i) :
    dotProduct u (A.mulVec v) ≤ dotProduct u (B.mulVec v) := by
  simp only [dotProduct,mulVec,Finset.mul_sum]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (e i j) (r j)) (l i)

omit [DecidableEq ι] in
theorem flow_pull (a : nn A) (e : below A B) {w h : ι → ℝ}
    (r : ∀ i, |w i| ≤ h i) (j : ι) :
    |Aᵀ.mulVec w j| ≤ Bᵀ.mulVec h j := by
  simp only [mulVec,dotProduct,transpose_apply]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [abs_mul,abs_of_nonneg (a _ _)]
  exact mul_le_mul (e i j) (r i) (abs_nonneg _) ((a i j).trans (e i j))

def back (D : Matrix ι ι ℝ) (t l : ℕ) (h : ι → ℝ) := (influence D t l)ᵀ.mulVec h

theorem lag_pair (D K : Matrix ι ι ℝ) (L t s : ℕ) (u v : ι → ℝ) :
    (∑ l ∈ range L, dotProduct (back D t l u) (K.mulVec (back D s l v))) =
      dotProduct u ((jointPast D K L t s).mulVec v) := by
  rw [jointPast,sum_mulVec,dotProduct_sum]
  apply sum_congr rfl
  intro i _
  rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec u (influence D t i),← mulVec_transpose]
  rfl

end Marked
end
end

/-! PairBudget -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B C D E K : Matrix ι ι ℝ} {d : ℝ}

def marks (D : Matrix ι ι ℝ) (I : Finset ℕ) (t : ℕ → ℕ) (u : ℕ → ι → ℝ) (l : ℕ) :=
  ∑ i ∈ I, back D (t i) l (u i)

def tariff (K : Matrix ι ι ℝ) (u : ℕ → ι → ℝ) (i j : ℕ) :=
  dotProduct (u i) (K.mulVec (u j))

theorem mark_expand (D K : Matrix ι ι ℝ) (I J : Finset ℕ) (L : ℕ)
    (t : ℕ → ℕ) (u : ℕ → ι → ℝ) :
    (∑ l ∈ range L, dotProduct (marks D I t u l) (K.mulVec (marks D J t u l))) =
      ∑ i ∈ I, ∑ j ∈ J, tariff (jointPast D K L (t i) (t j)) u i j := by
  simp only [marks,mulVec_sum,sum_dotProduct,dotProduct_sum]
  rw [sum_comm,Finset.sum_comm (s:=I) (t:=J)]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  exact sum_congr rfl fun i _ => lag_pair D K L (t i) (t j) (u i) (u j)

theorem mark_sum (a : nn K) (b : nn E) (k : Kᵀ = K) (e : Eᵀ = E)
    (h : d ∈ Set.Icc (0:ℝ) 1) (I J : Finset ℕ) {L : ℕ} {t : ℕ → ℕ}
    (r : ∀ i, t i ≤ L) {u : ℕ → ι → ℝ} (l : ∀ i j, 0 ≤ u i j) :
    2*d * (∑ m ∈ range L, dotProduct (marks (evolve (K*E) d) I t u m)
      (K.mulVec (marks (evolve (K*E) d) J t u m))) ≤
    ∑ i ∈ I, ∑ j ∈ J, tariff ((1+d) • cutKernel (K*E) K (2*L)) u i j := by
  rw [mark_expand,Finset.mul_sum]
  apply sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro j _
  have v := pairing_mono (past_bound a b k e h (r i) (r j)) (l i) (l j)
  rw [smul_mulVec,dotProduct_smul,smul_eq_mul] at v
  exact v

omit [DecidableEq ι] in
theorem signed_pairing {n L : ℕ} (f g : Jet n) (σ : Fin L × ι ≃ Fin (n+1))
    (W : Matrix ι ι ℝ) (w : W*Wᵀ = K) (d : ℝ) (x y : Field n) (α β : ℕ → ι → ℝ)
    (df : ∀ (m : Fin L) i, f.grad x (σ (m,i)) = Real.sqrt (2*d) * Wᵀ.mulVec (α m.val) i)
    (dg : ∀ (m : Fin L) i, g.grad y (σ (m,i)) = Real.sqrt (2*d) * Wᵀ.mulVec (β m.val) i)
    (hd : 0 ≤ d) :
    paired f g x y = 2*d * ∑ m ∈ range L, dotProduct (α m) (K.mulVec (β m)) := by
  rw [paired,← Equiv.sum_comp σ,Fintype.sum_prod_type,← Fin.sum_univ_eq_sum_range,Finset.mul_sum]
  apply sum_congr rfl
  intro m _
  rw [← w,← pull_pair,dotProduct,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [df,dg,mul_mul_mul_comm,Real.mul_self_sqrt (by positivity)]

end Marked
end
end

/-! GaussianCut -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B C D E K : Matrix ι ι ℝ} {d : ℝ}

variable {n L : ℕ} {W : Matrix ι ι ℝ} {σ : Fin L × ι ≃ Fin (n+1)}
  {u : ℕ → ι → ℝ} {t : ℕ → ℕ} {I J : Finset ℕ}

/-- Pointwise chain rule for a block, in white coordinates.
The signed sensitivities of the physical links are summed inside the square root pullback. -/
def kickRule (σ : Fin L × ι ≃ Fin (n+1)) (W D : Matrix ι ι ℝ)
    (d : ℝ) (t : ℕ → ℕ) (u : ℕ → ι → ℝ) (I : Finset ℕ) (f : Jet n) :=
  ∀ x, ∃ α : ℕ → ι → ℝ,
    (∀ (m : Fin L) i, f.grad x (σ (m,i)) = Real.sqrt (2*d)* Wᵀ.mulVec (α m.val) i) ∧
    ∀ m i, |α m i| ≤ marks D I t u m i

theorem gaussian_cut (a : nn K) (b : nn E) (k : Kᵀ = K) (e : Eᵀ = E)
    (h : d ∈ Set.Icc (0:ℝ) 1) (w : W*Wᵀ = K)
    (r : ∀ i, t i ≤ L) (l : ∀ i j, 0 ≤ u i j)
    {f g : Jet n}
    (p : kickRule σ W (evolve (K*E) d) d t u I f)
    (q : kickRule σ W (evolve (K*E) d) d t u J g) :
    |(∫ x, f.f x * g.f x ∂gaussian n) -
      (∫ x, f.f x ∂gaussian n)*(∫ y, g.f y ∂gaussian n)| ≤
      ∑ i ∈ I, ∑ j ∈ J, tariff ((1+d) • cutKernel (K*E) K (2*L)) u i j := by
  apply gaussian_cov
  intro x y
  obtain ⟨α,pf,mf⟩ := p x
  obtain ⟨β,pg,mg⟩ := q y
  rw [signed_pairing f g σ W w d x y α β pf pg h.1,abs_mul,
    abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h.1)]
  apply le_trans _ (mark_sum a b k e h I J r l)
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) h.1)
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ => pairing_abs a (mf m) (mg m))

theorem kick_pull (T : Field n → ℕ → ℕ → Matrix ι ι ℝ)
    (z : Field n → ℕ → ι → ℝ) {f : Jet n}
    (p : ∀ x i m, nn (T x i m))
    (s : ∀ x i m, below (T x i m) (influence D (t i) m))
    (l : ∀ x i j, |z x i j| ≤ u i j)
    (c : ∀ x (m : Fin L) j, f.grad x (σ (m,j)) = Real.sqrt (2*d) *
        Wᵀ.mulVec (∑ i ∈ I, (T x i m.val)ᵀ.mulVec (z x i)) j) :
    kickRule σ W D d t u I f := by
  intro x
  refine ⟨fun m => ∑ i ∈ I, (T x i m)ᵀ.mulVec (z x i),c x,fun m i => ?_⟩
  simp only [marks,Finset.sum_apply,Finset.sum_apply]
  exact (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun j _ => flow_pull (p x j m) (s x j m) (l x j) i)

end Marked
end
end

#print Marked.Jet
#check Marked.white_normal
#print axioms Marked.white_normal
#check Marked.gaussian_prob
#print axioms Marked.gaussian_prob
#check Marked.pair_pos
#print axioms Marked.pair_pos
#check Marked.pair_meas
#print axioms Marked.pair_meas
#check Marked.pair_eval
#print axioms Marked.pair_eval
#check Marked.pair_int
#print axioms Marked.pair_int
#check Marked.gaussian_eval
#print axioms Marked.gaussian_eval
#check Marked.pair_indep
#print axioms Marked.pair_indep
#check Marked.pair_prob
#print axioms Marked.pair_prob
#check Marked.mix_fixed
#print axioms Marked.mix_fixed
#check Marked.white_change
#print axioms Marked.white_change
#check Marked.density_change
#print axioms Marked.density_change
#check Marked.gaussian_shift
#print axioms Marked.gaussian_shift
#check Marked.speed_exp
#print axioms Marked.speed_exp
#check Marked.speed_big
#print axioms Marked.speed_big
#check Marked.score_limit
#print axioms Marked.score_limit
#check Marked.score_deriv
#print axioms Marked.score_deriv
#check Marked.tilt_derivative
#print axioms Marked.tilt_derivative
#check Marked.mix_diff
#print axioms Marked.mix_diff
#check Marked.move_diff
#print axioms Marked.move_diff
#check Marked.jet_move
#print axioms Marked.jet_move
#check Marked.mix_meas
#print axioms Marked.mix_meas
#check Marked.step_meas
#print axioms Marked.step_meas
#check Marked.jet_ibp
#print axioms Marked.jet_ibp
#check Marked.speed_integrable
#print axioms Marked.speed_integrable
#check Marked.coordinate_sum
#print axioms Marked.coordinate_sum
#check Marked.angle_deriv
#print axioms Marked.angle_deriv
#check Marked.price
#print axioms Marked.price
#check Marked.angle_bound
#print axioms Marked.angle_bound
#check Marked.endpoints
#print axioms Marked.endpoints
#check Marked.gaussian_cov
#print axioms Marked.gaussian_cov
#check Marked.mat_nonneg
#print axioms Marked.mat_nonneg
#check Marked.mat_left
#print axioms Marked.mat_left
#check Marked.mat_right
#print axioms Marked.mat_right
#check Marked.id_nn
#print axioms Marked.id_nn
#check Marked.power_nn
#print axioms Marked.power_nn
#check Marked.evolve_nn
#print axioms Marked.evolve_nn
#check Marked.evolve_le
#print axioms Marked.evolve_le
#check Marked.flow_dom
#print axioms Marked.flow_dom
#check Marked.tower_succ
#print axioms Marked.tower_succ
#check Marked.tower_diff
#print axioms Marked.tower_diff
#check Marked.tower_nn
#print axioms Marked.tower_nn
#check Marked.cut_step
#print axioms Marked.cut_step
#check Marked.cut_mono
#print axioms Marked.cut_mono
#check Marked.tower_cut
#print axioms Marked.tower_cut
#check Marked.euler_tower
#print axioms Marked.euler_tower
#check Marked.lag_step
#print axioms Marked.lag_step
#check Marked.lag_tower
#print axioms Marked.lag_tower
#check Marked.intertwine
#print axioms Marked.intertwine
#check Marked.times_two
#print axioms Marked.times_two
#check Marked.diagonal_terms
#print axioms Marked.diagonal_terms
#check Marked.pair_tower
#print axioms Marked.pair_tower
#check Marked.common_noise
#print axioms Marked.common_noise
#check Marked.euler_noise
#print axioms Marked.euler_noise
#check Marked.transpose_powers
#print axioms Marked.transpose_powers
#check Marked.past_ordered
#print axioms Marked.past_ordered
#check Marked.past_bound
#print axioms Marked.past_bound
#check Marked.pull_pair
#print axioms Marked.pull_pair
#check Marked.pairing_abs
#print axioms Marked.pairing_abs
#check Marked.pairing_mono
#print axioms Marked.pairing_mono
#check Marked.flow_pull
#print axioms Marked.flow_pull
#check Marked.lag_pair
#print axioms Marked.lag_pair
#check Marked.mark_expand
#print axioms Marked.mark_expand
#check Marked.mark_sum
#print axioms Marked.mark_sum
#check Marked.signed_pairing
#print axioms Marked.signed_pairing
#check Marked.gaussian_cut
#print axioms Marked.gaussian_cut
#check Marked.kick_pull
#print axioms Marked.kick_pull
