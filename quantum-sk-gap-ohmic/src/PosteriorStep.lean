module
public import MarkedClocks
public import MarkedGenerator


/-! Reflection -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

def reflectPair (c r : ℝ) : Pair n →ₗ[ℝ] Pair n where
  toFun z := (c • z.1 + r • z.2, r • z.1 - c • z.2)
  map_add' := by intro x y; ext i <;> simp [smul_eq_mul] <;> ring
  map_smul' := by
    intro a z
    ext i <;> simp [smul_eq_mul] <;> ring

theorem reflect_twice {c r : ℝ} (h : c^2 + r^2 = 1) (z : Pair n) :
    reflectPair c r (reflectPair c r z) = z := by
  ext i <;> simp [reflectPair,smul_eq_mul]
  · linear_combination z.1 i * h
  · linear_combination z.2 i * h

theorem reflect_volume {c r : ℝ} (h : c^2 + r^2 = 1) :
    Measure.map (reflectPair c r) (volume : Measure (Pair n)) = volume := by
  let L := reflectPair (n:=n) c r
  have e : L.comp L = LinearMap.id := LinearMap.ext (reflect_twice h)
  have v := congrArg LinearMap.det e
  rw [LinearMap.det_comp,LinearMap.det_id] at v
  have a : |LinearMap.det L| = 1 := by
    rcases eq_or_eq_neg_of_sq_eq_sq (a:=LinearMap.det L) (b:=(1:ℝ)) (by simpa [sq]) with p|p <;> simp [p]
  have d : LinearMap.det L ≠ 0 := by intro z; rw [z,abs_zero] at a; norm_num at a
  have : (volume : Measure (Pair n)).IsAddHaarMeasure := by rw [Measure.volume_eq_prod]; exact Measure.prod.instIsAddHaarMeasure (volume : Measure (Field n)) (volume : Measure (Field n))
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ d,abs_inv,a,inv_one,ENNReal.ofReal_one,one_smul]

theorem reflect_density {c r : ℝ} (h : c^2 + r^2 = 1) (z : Pair n) :
    pairDensity (reflectPair c r z) = pairDensity z := by
  simp only [pairDensity,white,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  simp only [reflectPair,LinearMap.coe_mk,AddHom.coe_mk,Pi.add_apply,Pi.sub_apply,
    Pi.smul_apply,smul_eq_mul,gauss,div_mul_div_comm,← Real.exp_add]
  congr 2
  linear_combination -(z.1 i ^2 + z.2 i ^2)/2 * h

theorem reflect_eval {c r : ℝ} (h : c^2 + r^2 = 1)
    {f : Pair n → ℝ} (m : Measurable f) :
    (∫ z, f (reflectPair c r z) ∂pairLaw n) = ∫ z, f z ∂pairLaw n := by
  rw [pair_eval,pair_eval]
  have q : Measurable (reflectPair (n:=n) c r) := (reflectPair c r).continuous_of_finiteDimensional.measurable
  have b := integral_map (μ:=(volume : Measure (Pair n))) q.aemeasurable
    ((pair_meas n).mul m).aestronglyMeasurable
  rw [reflect_volume h] at b
  simpa only [Pi.mul_apply, reflect_density h] using b.symm

end Marked
end
end

/-! Swap -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

theorem boundInt {E : Type} [MeasurableSpace E] {μ : Measure E} [IsFiniteMeasure μ]
    {f : E → ℝ} (m : Measurable f) {C : ℝ} (b : ∀ x, |f x| ≤ C) : Integrable f μ :=
  (integrable_const C).mono' m.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact b x)

theorem boundAvg {E : Type} [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    {f : E → ℝ} {C : ℝ} (b : ∀ x, |f x| ≤ C) : |∫ x, f x ∂μ| ≤ C := by
  have a := norm_integral_le_of_norm_le_const (μ:=μ) (C:=C) (f:=f)
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact b x)
  simpa using a

theorem twoWhite {f : Pair n → ℝ} (i : Integrable f (pairLaw n)) :
    (∫ u, ∫ v, f (u,v) ∂gaussian n ∂gaussian n) = ∫ z, f z ∂pairLaw n := by
  have I := (pair_int f).mp i
  rw [Measure.volume_eq_prod] at I
  rw [pair_eval,Measure.volume_eq_prod,integral_prod _ I,gaussian_eval]
  apply integral_congr_ae
  filter_upwards with u
  rw [gaussian_eval,← integral_const_mul]
  simp only [pairDensity,mul_assoc]

def ouPt (s : Field n) (c r : ℝ) (u z : Field n) : Field n :=
  s + (c • (u - s) + r • z)

theorem ouM {E : Type} [MeasurableSpace E] {c r : E → ℝ} {u z : E → Field n}
    (s : Field n) (a : Measurable c) (b : Measurable r) (d : Measurable u) (e : Measurable z) :
    Measurable (fun v => ouPt s (c v) (r v) (u v) (z v)) := by
  unfold ouPt
  fun_prop

theorem pairSwap (s : Field n) {c r : ℝ} (h : c^2 + r^2 = 1) (v w : tests (Field n)) :
    (∫ u, v.val (u+s) * (∫ z, w.val (ouPt s c r (u+s) z) ∂gaussian n) ∂gaussian n) =
    (∫ u, w.val (u+s) * (∫ z, v.val (ouPt s c r (u+s) z) ∂gaussian n) ∂gaussian n) := by
  let F := fun (a b : tests (Field n)) (z : Pair n) =>
    a.val (z.1+s) * b.val (ouPt s c r (z.1+s) z.2)
  have m (a b : tests (Field n)) : Measurable (F a b) :=
    (a.property.1.comp (measurable_fst.add measurable_const)).mul
      (b.property.1.comp (ouM s measurable_const measurable_const
        (measurable_fst.add measurable_const) measurable_snd))
  have t (a b : tests (Field n)) :
      (∫ u, a.val (u+s) * (∫ z, b.val (ouPt s c r (u+s) z) ∂gaussian n) ∂gaussian n) =
      ∫ z, F a b z ∂pairLaw n := by
    have := pair_prob n
    obtain ⟨_,A,ha⟩ := a.property
    obtain ⟨_,B,hb⟩ := b.property
    have l : Integrable (F a b) (pairLaw n) := by
      apply boundInt (m a b) (C:=A*B)
      intro z
      unfold F
      rw [abs_mul]
      exact mul_le_mul (ha _) (hb _) (abs_nonneg _) ((abs_nonneg _).trans (ha 0))
    simp_rw [← twoWhite l,← integral_const_mul]
    rfl
  rw [t v w,t w v,← reflect_eval h (m v w)]
  apply integral_congr_ae
  filter_upwards with z
  have a (x : Pair n) : ouPt s c r (x.1+s) x.2 = (reflectPair c r x).1 + s := by
    rw [ouPt,add_sub_cancel_right,add_comm]; rfl
  unfold F
  rw [a,reflect_twice h,a,mul_comm]

end Marked
end
end

/-! Mixture -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

structure MeshData (n : ℕ) where
  Γ : ℝ
  δ : ℝ
  h : ℝ
  K : ℝ → ℝ
  x : Field n
  a : 0 < Γ
  d : 0 < δ
  sk : Spectral K

variable (D : MeshData n)
def lawX := noiseLaw D.Γ D.δ D.h D.K D.x
def draw := condLaw D.Γ D.δ D.h D.K D.x
def atomX := source (root D.x D.δ D.K) D.δ
def spinX := gibbs D.Γ D.δ D.h D.K D.x

theorem lawX_prob : IsProbabilityMeasure (lawX D) := posterior_probability D.a D.d D.h D.sk D.x

theorem draw_sum (u : Field n) : ∑ b, draw D u b = 1 :=
  cond_prob D.a D.d D.h D.K D.x u

theorem draw_pos (u : Field n) (b : Spins n) : 0 < draw D u b :=
  (chain_prob (rho_range D.a D.d)
    (v:=fields D.δ D.h (fieldOf (root D.x D.δ D.K) u)) (fun _ _ => Real.exp_pos _)).1 b

theorem draw_meas (b : Spins n) : Measurable (fun u => draw D u b) :=
  (law_meas _ _ _ b).comp (field_meas _)

theorem draw_abs (u : Field n) (f : Spins n → ℝ) :
    |∑ b, draw D u b * f b| ≤ ∑ b, draw D u b * |f b| := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact le_of_eq (sum_congr rfl fun b _ => by rw [abs_mul,abs_of_pos (draw_pos D u b)])

theorem draw_bound (u : Field n) {f : Spins n → ℝ} {C : ℝ} (l : ∀ b, |f b| ≤ C) :
    |∑ b, draw D u b * f b| ≤ C := by
  refine (draw_abs D u f).trans ((sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_left (l b) (draw_pos D _ b).le).trans ?_)
  rw [← Finset.sum_mul,draw_sum,one_mul]

theorem jointTest {f : Spins n → Field n → ℝ} (m : ∀ b, Measurable (f b))
    {C : ℝ} (v : ∀ b u, |f b u| ≤ C) :
    (∫ u, ∑ b, draw D u b * f b u ∂lawX D) =
    ∑ b, spinX D b * (∫ z, f b (z+atomX D b) ∂gaussian n) := by
  let g := fun b u => spinX D b * (white (u-atomX D b) * f b u)
  have eq (u : Field n) : density D.Γ D.δ D.h D.K D.x u *
      (∑ b, draw D u b * f b u) = ∑ b, g b u := by
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro b _
    unfold draw g
    rw [← mul_assoc,condition D.a D.d,joint_translate _ _ D.d D.sk]
    unfold atomX spinX gibbs partition
    ring
  have ig (b : Spins n) : Integrable (g b) := by
    apply Integrable.const_mul
    have l : Measurable (white (n:=n)) := by unfold white gauss; fun_prop
    apply (((white_normal n).1.comp_sub_right (atomX D b)).mul_const C).mono'
      ((l.comp (measurable_id.sub measurable_const)).mul (m b)).aestronglyMeasurable
    filter_upwards with u
    rw [Real.norm_eq_abs,Pi.mul_apply,Function.comp_apply,abs_mul,abs_of_pos (white_pos _)]
    exact mul_le_mul_of_nonneg_left (v _ _) (white_pos _).le
  rw [lawX,posterior_eval D.a D.d]
  simp_rw [eq]
  rw [integral_finsetSum _ (fun b _ => ig b)]
  apply sum_congr rfl
  intro b _
  rw [← integral_add_right_eq_self (g b) (atomX D b),gaussian_eval]
  simp only [g,add_sub_cancel_right,integral_const_mul]

theorem whiteMeas {E : Type} [MeasurableSpace E] {f : E → Field n → ℝ}
    (hf : Measurable (fun p : E × Field n => f p.1 p.2)) :
    Measurable (fun u => ∫ z, f u z ∂gaussian n) := by
  have := gaussian_prob n
  exact (StronglyMeasurable.integral_prod_right (f:=f) hf.stronglyMeasurable).measurable

end Marked
end
end

/-! Refresh -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable (D : MeshData n)
def refreshVal (c r : ℝ) (v : Field n → ℝ) (u : Field n) :=
  ∑ b, draw D u b * ∫ z, v (ouPt (atomX D b) c r u z) ∂gaussian n

theorem refreshMeas {E : Type} [MeasurableSpace E] {f : E → Field n → ℝ}
    {u : E → Field n} {c r : E → ℝ} (hu : Measurable u) (hc : Measurable c) (hr : Measurable r)
    (hf : Measurable (fun p : E × Field n => f p.1 p.2)) :
    Measurable (fun e => refreshVal D (c e) (r e) (f e) (u e)) := by
  apply Finset.measurable_fun_sum
  intro b _
  apply ((draw_meas D b).comp hu).mul
  apply whiteMeas
  exact hf.comp (measurable_fst.prodMk (ouM _ (hc.comp measurable_fst) (hr.comp measurable_fst)
    (hu.comp measurable_fst) measurable_snd))

theorem refreshBound (c r : ℝ) {f : Field n → ℝ} {C : ℝ} (b : ∀ x, |f x| ≤ C)
    (u : Field n) : |refreshVal D c r f u| ≤ C := by
  have := gaussian_prob n
  exact draw_bound D u (fun _ => boundAvg fun _ => b _)

theorem ouInt (s : Field n) (c r : ℝ) (u : Field n) (v : tests (Field n)) :
    Integrable (fun z => v.val (ouPt s c r u z)) (gaussian n) := by
  have := gaussian_prob n
  obtain ⟨m,C,h⟩ := v.property
  exact boundInt (m.comp (ouM s measurable_const measurable_const measurable_const
      measurable_id)) (C:=C) (fun _ => h _)

def refresh (c r : ℝ) : Module.End ℝ (tests (Field n)) where
  toFun v := ⟨refreshVal D c r v.val, by
    obtain ⟨m,C,b⟩ := v.property
    exact ⟨refreshMeas D (f:=fun _ => v.val) measurable_id measurable_const measurable_const
      (m.comp measurable_snd), C, refreshBound D c r b⟩⟩
  map_add' v w := by
    apply Subtype.ext
    funext u
    change refreshVal D c r (v.val + w.val) u =
      refreshVal D c r v.val u + refreshVal D c r w.val u
    simp only [refreshVal,Pi.add_apply,integral_add (ouInt _ _ _ _ v) (ouInt _ _ _ _ w),
      mul_add,sum_add_distrib]
  map_smul' a v := by
    apply Subtype.ext
    funext u
    change refreshVal D c r (a • v.val) u = a * refreshVal D c r v.val u
    simp only [refreshVal, Pi.smul_apply,smul_eq_mul,integral_const_mul,Finset.mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem refreshMono (c r : ℝ) : Monotone (refresh D c r) := by
  intro v w h u
  exact sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
    (integral_mono (ouInt (atomX D b) c r u v) (ouInt _ _ _ _ w) (fun _ => h _))
    (draw_pos D u b).le

theorem refreshUnit (c r : ℝ) : refresh D c r (constTest _) = constTest _ := by
  have := gaussian_prob n
  apply Subtype.ext
  funext u
  change refreshVal D c r (fun _ => 1) u = 1
  simp [refreshVal,draw_sum]

theorem refreshPair (c r : ℝ) (v w : tests (Field n)) :
    innerTest (lawX D) v (refresh D c r w) =
      ∑ b, spinX D b * ∫ u, v.val (u+atomX D b) *
        (∫ z, w.val (ouPt (atomX D b) c r (u+atomX D b) z) ∂gaussian n) ∂gaussian n := by
  have := gaussian_prob n
  obtain ⟨l,A,a⟩ := v.property
  obtain ⟨m,B,q⟩ := w.property
  let f := fun b u => v.val u * ∫ z, w.val (ouPt (atomX D b) c r u z) ∂gaussian n
  have h : ∀ b, Measurable (f b) := fun b =>
    l.mul (whiteMeas (m.comp (ouM _ measurable_const measurable_const measurable_fst measurable_snd)))
  have k : ∀ b u, |f b u| ≤ A * B := by
    intro b u
    unfold f
    rw [abs_mul]
    exact mul_le_mul (a _) (boundAvg fun _ => q _) (abs_nonneg _) ((abs_nonneg _).trans (a 0))
  refine Eq.trans ?_ (jointTest D h k)
  apply integral_congr_ae
  filter_upwards with u
  change v.val u * refreshVal D c r w.val u = _
  rw [refreshVal,Finset.mul_sum]
  exact sum_congr rfl fun b _ => mul_left_comm _ _ _

theorem refreshBalance {c r : ℝ} (h : c^2 + r^2 = 1) : balanced (lawX D) (refresh D c r) := by
  intro v w
  rw [inner_comm _ _ w,refreshPair,refreshPair]
  exact sum_congr rfl fun b _ => congrArg (spinX D b * ·) (pairSwap _ h v w)

end Marked
end
end

/-! Powers -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable (D : MeshData n)
theorem symmetricPow {E : Type} [MeasurableSpace E] {μ : Measure E}
    {A : Module.End ℝ (tests E)} (h : balanced μ A) (j : ℕ) : balanced μ (A^j) := by
  induction j with
  | zero => rw [pow_zero]; intro v w; rfl
  | succ j ih =>
    intro v w
    conv_lhs => rw [pow_succ,Module.End.mul_apply,ih,h]
    rw [pow_succ', Module.End.mul_apply]

theorem symmetricMean {E : Type} [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    {A : Module.End ℝ (tests E)} (h : balanced μ A) (u : A (constTest _) = constTest _)
    (v : tests E) : expect μ (A v) = expect μ v := by
  have s := h (constTest E) v
  rw [u] at s
  change (∫ x, (A v).val x ∂μ) = ∫ x, v.val x ∂μ
  simpa [innerTest,constTest] using s

def decayX (t : ℝ) := Real.exp (-(max t 0))
def kickX (t : ℝ) := Real.sqrt (1 - decayX t ^ 2)
theorem decayRange (t : ℝ) : decayX t ∈ Set.Ioc (0:ℝ) 1 :=
  ⟨Real.exp_pos _,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right _ _))⟩

theorem decayCircle (t : ℝ) : decayX t ^2 + kickX t ^2 = 1 := by
  have h := decayRange t
  rw [kickX,Real.sq_sqrt (by nlinarith [h.1,h.2] : 0 ≤ 1 - decayX t ^2)]
  ring

def refreshed (t : ℝ) := refresh D (decayX t) (kickX t)

theorem refreshedJoint {E : Type} [MeasurableSpace E] {f : E → tests (Field n)}
    {t : E → ℝ} (a : Measurable t) (h : Measurable (fun p : E × Field n => (f p.1).val p.2))
    (j : ℕ) : Measurable (fun p : E × Field n =>
        ((refreshed D (t p.1) ^ j) (f p.1)).val p.2) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    simp only [pow_succ',Module.End.mul_apply]
    change Measurable (fun p : E × Field n => refreshVal D (decayX (t p.1)) (kickX (t p.1))
      (((refreshed D (t p.1)) ^ j) (f p.1)).val p.2)
    exact refreshMeas D (E:=E × Field n) (f:=fun p => ((refreshed D (t p.1) ^ j) (f p.1)).val)
      (u:=Prod.snd) (c:=fun p => decayX (t p.1)) (r:=fun p => kickX (t p.1))
      measurable_snd (by unfold decayX; fun_prop) (by unfold kickX decayX; fun_prop)
      (ih.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))

theorem unitPow {E : Type} [MeasurableSpace E] {A : Module.End ℝ (tests E)}
    (u : A (constTest _) = constTest _) (j : ℕ) : (A^j) (constTest _) = constTest _ := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ',Module.End.mul_apply,ih,u]

theorem monoPow {E : Type} [MeasurableSpace E] {A : Module.End ℝ (tests E)}
    (u : Monotone A) (j : ℕ) : Monotone (A^j) := by
  induction j with
  | zero => exact fun _ _ h => h
  | succ j ih =>
    intro v w h
    rw [pow_succ',Module.End.mul_apply,Module.End.mul_apply]
    exact u (ih h)

theorem swapJoint {E : Type} [MeasurableSpace E] {f : ℝ → tests E}
    (m : Measurable (fun p : ℝ × E => (f p.1).val p.2)) :
    Measurable (fun p : E × ℝ => (f p.2).val p.1) := m.comp measurable_swap

theorem refreshTimed (j : ℕ) (v : tests (Field n)) :
    Measurable (fun p : Field n × ℝ => ((refreshed D (p.2 / j) ^ j) v).val p.1) := by
  apply swapJoint (f:=fun t => (refreshed D (t/j)^j) v)
  apply refreshedJoint D (f:=fun _ => v) (t:=fun t : ℝ => t / j) _ _ j
  · exact measurable_id.div_const _
  · exact v.property.1.comp measurable_snd

def refreshFamily (j : ℕ) : Family (lawX D) where
  U t := refreshed D (t/j) ^ j
  mono t := monoPow (refreshMono D (decayX (t/j)) (kickX (t/j))) j
  unit t := unitPow (refreshUnit D (decayX (t/j)) (kickX (t/j))) j
  joint v := refreshTimed D j v
  symm t := symmetricPow (refreshBalance D (decayCircle (t/j))) j

theorem refreshStationary (j : ℕ) (t : ℝ) (v : tests (Field n)) :
    (∫ u, ((refreshFamily D j).U t v).val u ∂lawX D) = ∫ u, v.val u ∂lawX D := by
  have := lawX_prob D
  exact symmetricMean ((refreshFamily D j).symm t) ((refreshFamily D j).unit t) v

end Marked
end
end

/-! Tilt -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

open Real
theorem gaussian_int (f : Field n → ℝ) :
    Integrable f (gaussian n) ↔ Integrable (fun z => white z * f z) := by
  have m : Measurable (white (n:=n)) := by unfold white gauss; fun_prop
  have h := integrable_withDensity_iff_integrable_coe_smul₀ (g:=f)
    (μ:=(volume : Measure (Field n))) m.real_toNNReal.aemeasurable
  simpa only [gaussian,Real.coe_toNNReal _ (white_pos _).le,ENNReal.coe_nnreal_eq,
    smul_eq_mul] using h

def tiltX (s z : Field n) := exp (∑ i, (s i*z i - s i^2/2))

theorem tiltWeight (s z : Field n) : white (z-s) = white z * tiltX s z := by
  rw [white,white,tiltX,exp_sum,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [Pi.sub_apply,gauss,gauss,div_mul_eq_mul_div,← exp_add]
  ring_nf

theorem shiftWhite (s : Field n) (f : Field n → ℝ) :
    (∫ z, f (z+s) ∂gaussian n) = ∫ z, tiltX s z * f z ∂gaussian n := by
  rw [gaussian_eval,gaussian_eval,
    ← integral_sub_right_eq_self (fun z => white z * f (z + s)) s]
  simp only [tiltWeight,sub_add_cancel,mul_assoc]

theorem tiltInt (s : Field n) : Integrable (tiltX s) (gaussian n) := by
  rw [gaussian_int]
  simpa only [tiltWeight] using ((white_normal n).1.comp_sub_right s)

theorem tiltOne (s : Field n) : (∫ z, tiltX s z ∂gaussian n) = 1 := by
  have := gaussian_prob n
  simpa using (shiftWhite s (fun _ => 1)).symm

theorem tiltPair (s v : Field n) (z : Field n) :
    tiltX s z * tiltX v z = exp (∑ i, s i * v i) * tiltX (s+v) z := by
  simp only [tiltX,← exp_add,← sum_add_distrib,Pi.add_apply]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

theorem tiltPairInt (s v : Field n) :
    Integrable (fun z => tiltX s z * tiltX v z) (gaussian n) := by
  simp_rw [tiltPair]
  exact (tiltInt _).const_mul _

theorem tiltPairAvg (s v : Field n) :
    (∫ z, tiltX s z * tiltX v z ∂gaussian n) = exp (∑ i, s i * v i) := by
  simp_rw [tiltPair,integral_const_mul,tiltOne,mul_one]

end Marked
end
end

/-! Chi -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

open Real
variable {I : Type} [Fintype I] (w : I → ℝ) (s : I → Field n)

def mixTilt (z : Field n) := ∑ b, w b * tiltX (s b) z

theorem mixTiltInt : Integrable (mixTilt w s) (gaussian n) :=
  integrable_finsetSum _ fun b _ => (tiltInt (s b)).const_mul _

theorem mixTiltOne (hw : ∑ b, w b = 1) :
    (∫ z, mixTilt w s z ∂gaussian n) = 1 := by
  unfold mixTilt
  rw [integral_finsetSum _ (fun b _ => (tiltInt (s b)).const_mul _)]
  simp_rw [integral_const_mul,tiltOne,mul_one,hw]

theorem mixTiltSq :
    Integrable (fun z => (mixTilt w s z)^2) (gaussian n) ∧
    (∫ z, (mixTilt w s z)^2 ∂gaussian n) =
      ∑ b, w b * ∑ a, w a * exp (∑ i, s b i * s a i) := by
  let G := fun b a z => w b * (w a * (tiltX (s b) z * tiltX (s a) z))
  have j (b a : I) : Integrable (G b a) (gaussian n) :=
    ((tiltPairInt _ _).const_mul _).const_mul _
  have k (b : I) : Integrable (fun z => ∑ a, G b a z) (gaussian n) :=
    integrable_finsetSum _ fun a _ => j b a
  have l (z : Field n) : (mixTilt w s z)^2 = ∑ b, ∑ a, G b a z := by
    simp only [mixTilt,sq,Finset.sum_mul,Finset.mul_sum]
    apply sum_congr rfl
    intro b _
    apply sum_congr rfl
    intro a _
    unfold G
    ring
  simp_rw [l]
  refine ⟨integrable_finsetSum _ (fun b _ => k b),?_⟩
  rw [integral_finsetSum _ (fun b _ => k b)]
  apply sum_congr rfl
  intro b _
  rw [integral_finsetSum _ (fun a _ => j b a),Finset.mul_sum]
  simp only [G,integral_const_mul,tiltPairAvg]

theorem mixTiltVar (hw : ∑ b, w b = 1) :
    Integrable (fun z => (mixTilt w s z - 1)^2) (gaussian n) ∧
    (∫ z, (mixTilt w s z - 1)^2 ∂gaussian n) =
      (∑ b, w b * ∑ a, w a * exp (∑ i, s b i * s a i)) - 1 := by
  have := gaussian_prob n
  have a := mixTiltSq w s
  have b := (mixTiltInt w s).const_mul 2
  simp_rw [show ∀ x : ℝ, (x-1)^2 = x^2 - 2*x + 1 from fun _ => by ring]
  refine ⟨(a.1.sub' b).add (integrable_const _),?_⟩
  rw [integral_add (a.1.sub' b) (integrable_const _), integral_sub a.1 b, a.2,
      integral_const_mul,mixTiltOne w s hw]
  simp
  ring

end Marked
end
end

/-! Center -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

open Real
variable {I : Type} [Fintype I] {w : I → ℝ} {s : I → Field n}

theorem centeredCost (hw : ∑ b, w b = 1) (p : ∀ b, 0 ≤ w b)
    (z : ∀ i, ∑ a, w a * s a i = 0) {L : ℝ} (l : L ≤ 1)
    (u : ∀ b a, |∑ i, s b i * s a i| ≤ L) :
    (∫ t, (mixTilt w s t - 1)^2 ∂gaussian n) ≤ L^2 := by
  rw [(mixTiltVar w s hw).2,sub_le_iff_le_add]
  have k (b : I) : (∑ a, w a * exp (∑ i, s b i * s a i)) ≤ L^2+1 := by
    have zero : ∑ a, w a * (∑ i, s b i * s a i) = 0 := by
      simp_rw [Finset.mul_sum,mul_left_comm (w _) (s b _)]
      rw [sum_comm]
      simp_rw [← Finset.mul_sum,z,mul_zero,sum_const_zero]
    calc
      _ ≤ ∑ a, w a * (L^2+1 + ∑ i, s b i * s a i) := by
        apply sum_le_sum
        intro a _
        apply mul_le_mul_of_nonneg_left _ (p a)
        have i := (le_abs_self _).trans (abs_exp_sub_one_sub_id_le ((u b a).trans l))
        linarith [sq_le_sq' (abs_le.mp (u b a)).1 (abs_le.mp (u b a)).2]
      _ = _ := by simp only [mul_add,sum_add_distrib,zero,← Finset.sum_mul,hw,one_mul,add_zero]
  refine (sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (k b) (p b)).trans ?_
  rw [← Finset.sum_mul,hw,one_mul]

theorem singleCost (s : Field n) (a : ∑ i, s i^2 ≤ 1) :
    (∫ z, (tiltX s z - 1)^2 ∂gaussian n) ≤ 2 * ∑ i, s i^2 := by
  have l : (∫ z, (tiltX s z - 1)^2 ∂gaussian n) = exp (∑ i, s i^2) - 1 := by
    simpa [mixTilt,sq] using (mixTiltVar (fun _ : Unit => (1:ℝ)) (fun _ => s) (by simp)).2
  rw [l]
  have u : 0 ≤ ∑ i, s i^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have t := (le_abs_self _).trans (abs_exp_sub_one_sub_id_le ((abs_of_nonneg u).le.trans a))
  nlinarith

end Marked
end
end

#print Marked.MeshData
#check Marked.reflect_twice
#print axioms Marked.reflect_twice
#check Marked.reflect_volume
#print axioms Marked.reflect_volume
#check Marked.reflect_density
#print axioms Marked.reflect_density
#check Marked.reflect_eval
#print axioms Marked.reflect_eval
#check Marked.boundInt
#print axioms Marked.boundInt
#check Marked.boundAvg
#print axioms Marked.boundAvg
#check Marked.twoWhite
#print axioms Marked.twoWhite
#check Marked.ouM
#print axioms Marked.ouM
#check Marked.pairSwap
#print axioms Marked.pairSwap
#check Marked.lawX_prob
#print axioms Marked.lawX_prob
#check Marked.draw_sum
#print axioms Marked.draw_sum
#check Marked.draw_pos
#print axioms Marked.draw_pos
#check Marked.draw_meas
#print axioms Marked.draw_meas
#check Marked.draw_abs
#print axioms Marked.draw_abs
#check Marked.draw_bound
#print axioms Marked.draw_bound
#check Marked.jointTest
#print axioms Marked.jointTest
#check Marked.whiteMeas
#print axioms Marked.whiteMeas
#check Marked.refreshMeas
#print axioms Marked.refreshMeas
#check Marked.refreshBound
#print axioms Marked.refreshBound
#check Marked.ouInt
#print axioms Marked.ouInt
#check Marked.refreshMono
#print axioms Marked.refreshMono
#check Marked.refreshUnit
#print axioms Marked.refreshUnit
#check Marked.refreshPair
#print axioms Marked.refreshPair
#check Marked.refreshBalance
#print axioms Marked.refreshBalance
#check Marked.symmetricPow
#print axioms Marked.symmetricPow
#check Marked.symmetricMean
#print axioms Marked.symmetricMean
#check Marked.decayRange
#print axioms Marked.decayRange
#check Marked.decayCircle
#print axioms Marked.decayCircle
#check Marked.refreshedJoint
#print axioms Marked.refreshedJoint
#check Marked.unitPow
#print axioms Marked.unitPow
#check Marked.monoPow
#print axioms Marked.monoPow
#check Marked.swapJoint
#print axioms Marked.swapJoint
#check Marked.refreshTimed
#print axioms Marked.refreshTimed
#check Marked.refreshStationary
#print axioms Marked.refreshStationary
#check Marked.gaussian_int
#print axioms Marked.gaussian_int
#check Marked.tiltWeight
#print axioms Marked.tiltWeight
#check Marked.shiftWhite
#print axioms Marked.shiftWhite
#check Marked.tiltInt
#print axioms Marked.tiltInt
#check Marked.tiltOne
#print axioms Marked.tiltOne
#check Marked.tiltPair
#print axioms Marked.tiltPair
#check Marked.tiltPairInt
#print axioms Marked.tiltPairInt
#check Marked.tiltPairAvg
#print axioms Marked.tiltPairAvg
#check Marked.mixTiltInt
#print axioms Marked.mixTiltInt
#check Marked.mixTiltOne
#print axioms Marked.mixTiltOne
#check Marked.mixTiltSq
#print axioms Marked.mixTiltSq
#check Marked.mixTiltVar
#print axioms Marked.mixTiltVar
#check Marked.centeredCost
#print axioms Marked.centeredCost
#check Marked.singleCost
#print axioms Marked.singleCost
