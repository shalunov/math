module
public import PosteriorLimit


/-! Addition -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable (D : MeshData n)
theorem decayAdd {t v : ℝ} (a : 0 ≤ t) (b : 0 ≤ v) :
    decayX (t+v) = decayX t * decayX v := by
  unfold decayX
  rw [max_eq_left (add_nonneg a b),max_eq_left a,max_eq_left b,neg_add,Real.exp_add]

theorem circleAdd {t v : ℝ} (a : 0 < t) (b : 0 ≤ v) :
    (decayX v * kickX t / kickX (t+v))^2 + (kickX v / kickX (t+v))^2 = 1 := by
  rw [div_pow,div_pow,← add_div,div_eq_iff (sq_pos_of_pos (kickPos (add_pos_of_pos_of_nonneg a b))).ne']
  have e := decayCircle (t+v)
  rw [decayAdd a.le b] at e
  linear_combination decayX v^2*(decayCircle t) + decayCircle v - e

theorem moveAdd {t v : ℝ} (a : 0 < t) (b : 0 ≤ v) (s x : Field n) (z : Pair n) :
    moveX v s (moveX t s x z.1) z.2 =
    moveX (t+v) s x (reflectPair (decayX v*kickX t/kickX (t+v)) (kickX v/kickX (t+v)) z).1 := by
  have p := (kickPos (add_pos_of_pos_of_nonneg a b)).ne'
  ext i
  simp only [moveX,ouPt,reflectPair,LinearMap.coe_mk,AddHom.coe_mk,
    Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,decayAdd a.le b]
  rw [mul_add (kickX (t+v)),← mul_assoc (kickX (t+v)),← mul_assoc (kickX (t+v)),
    mul_div_cancel₀ _ p,mul_div_cancel₀ _ p]
  ring

def frozenX (t : ℝ) (s : Field n) (v : tests (Field n)) : tests (Field n) :=
  ⟨fun x => ∫ z, v.val (moveX t s x z) ∂gaussian n,by
    have := gaussian_prob n
    obtain ⟨m,C,b⟩ := v.property
    have j : Measurable (fun p : Field n × Field n => v.val (moveX t s p.1 p.2)) :=
      m.comp (ouM _ measurable_const measurable_const measurable_fst measurable_snd)
    exact ⟨whiteMeas j,C,fun _ => boundAvg fun _ => b _⟩⟩

theorem frozenBound (t : ℝ) (s : Field n) {v : tests (Field n)}
    {C : ℝ} (b : ∀ z, |v.val z| ≤ C) (x : Field n) : |(frozenX t s v).val x| ≤ C := by
  have := gaussian_prob n
  exact boundAvg fun _ => b _

theorem frozenAdd {t r : ℝ} (a : 0 < t) (b : 0 ≤ r) (s x : Field n) (v : tests (Field n)) :
    (frozenX t s (frozenX r s v)).val x = (frozenX (t+r) s v).val x := by
  have := pair_prob n
  let f := fun z : Pair n => v.val (moveX r s (moveX t s x z.1) z.2)
  let g := fun z : Pair n => v.val (moveX (t+r) s x z.1)
  obtain ⟨l,C,d⟩ := v.property
  have m : Measurable f := l.comp
    (ouM _ measurable_const measurable_const
      (ouM _ measurable_const measurable_const measurable_const measurable_fst) measurable_snd)
  have p : Measurable g := l.comp
    (ouM _ measurable_const measurable_const measurable_const measurable_fst)
  have h : Integrable f (pairLaw n) := boundInt m (fun _ => d _)
  refine (twoWhite h).trans ?_
  have j := reflect_eval (circleAdd a b) p
  have e : f = fun z => g (reflectPair (decayX r*kickX t/kickX (t+r))
      (kickX r/kickX (t+r)) z) := funext fun z => congrArg v.val (moveAdd a b s x z)
  rw [e,j]
  exact (first_white (fun z => v.val (moveX (t+r) s x z))).trans (gaussian_eval _).symm

theorem nextJumpFrom {t : ℝ} (a : 0 ≤ t) (x y : Field n) :
    Integrable (fun z => sqX (x-nextX D t y z)) (gaussian n) ∧
    (∫ z, sqX (x-nextX D t y z) ∂gaussian n) ≤ sqX (x-y) + 2*t * lifeX D x := by
  have u (z : Field n) : x-nextX D t y z =
      decayX t • (x-y) + (1-decayX t) • (x-centerX D y) + (-kickX t) • z := by
    unfold nextX
    rw [moveExpand]
    ext i
    simp [smul_eq_mul]
    ring
  simp_rw [u]
  refine ⟨(squareAffine _ _).1,?_⟩
  rw [(squareAffine _ _).2,neg_sq]
  have l := decayRange t
  have p := sqConvex ⟨l.1.le,l.2⟩ (x-y) (x-centerX D y)
  unfold lifeX
  nlinarith only [p, mul_le_of_le_one_left (sqNN (x-y)) l.2,
    mul_le_mul_of_nonneg_right (decayShort a) (sqNN (x-centerX D y)),
    mul_le_mul_of_nonneg_right (kickSq a) (whiteNN n),
    mul_le_mul_of_nonneg_left (subSqLe x (centerX D y)) a,
    mul_le_mul_of_nonneg_left (centerCap D y) a, mul_nonneg a (whiteNN n)]

end Marked
end
end

/-! Refinement -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable (D : MeshData n)

theorem frozenCompare {t : ℝ} (a : 0 < t) (H : FineX D) {v : tests (Field n)}
    (b : ∀ z, |v.val z| ≤ 1) (x y : Field n) (k : ℕ) :
    upX ((frozenX (k*t) (centerX D x) v).val y) ≤
    ((evolveX D t ^ k) (liftedX v)).val y +
      (6*(k*t)*sqX (x-y) + 6*(k*t)^2 * lifeX D x) := by
  have := gaussian_prob n
  induction k generalizing y with
  | zero =>
    have g : (frozenX 0 (centerX D x) v).val y = v.val y := by
      change (∫ z, v.val (moveX 0 (centerX D x) y z) ∂gaussian n) = v.val y
      simp [stepStatic le_rfl]
    rw [Nat.cast_zero,zero_mul,g,pow_zero,Module.End.one_apply]
    simp [liftedX]
  | succ k ih =>
    let w := frozenX (k*t) (centerX D x) v
    let W := ((evolveX D t)^k) (liftedX v)
    have g := frozenStep D a H (frozenBound t (centerX D x) (frozenBound (k*t) (centerX D x) b) y)
      (v:=w) (frozenBound _ _ b) x y
    change (1+2*(frozenX t (centerX D x) w).val y) *
      ((frozenX t (centerX D x) w).val y - _) ≤ _ at g
    rw [sub_self,mul_zero] at g
    have f := nextJumpFrom D a.le x y
    have m := (f.1.const_mul (6*(k*t))).fun_add
      (integrable_const (6*((k:ℝ)*t)^2 * lifeX D x))
    have i := nextInt D t y W
    have r := integral_mono (nextInt D t y (liftedX w)) (i.fun_add m)
      (fun z => ih (nextX D t y z))
    rw [integral_add i m,integral_add (f.1.const_mul _) (integrable_const _),
      integral_const_mul,integral_const,probReal_univ,one_smul] at r
    rw [Nat.cast_succ,add_mul,one_mul,add_comm ((k:ℝ)*t),← frozenAdd a (by positivity),
      pow_succ',Module.End.mul_apply]
    change upX ((frozenX t (centerX D x) w).val y) ≤ (evolveX D t W).val y + _
    rw [evolveVal]
    rw [evolveVal] at g
    linarith only [r,g,mul_le_mul_of_nonneg_left f.2 (by positivity : 0 ≤ 6*(k*t)),
      mul_nonneg (sq_nonneg t) (lifePos D x).le]

theorem refineCharge {t : ℝ} (a : 0 < t) (H : FineX D) (j : ℕ) :
    ChargeX D (evolveX D (j*t)) t j (6*(j*t)^2) := by
  intro v b x
  have h := frozenCompare D a H b x x j
  rw [sub_self,show sqX (0 : Field n) = 0 by simp [sqX],mul_zero,zero_add] at h
  exact h

end Marked
end
end

/-! AllRate -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable (D : MeshData n)
theorem compareAll {A : MoveOp n} {t L : ℝ} {j : ℕ} {m : ℕ} {q : ℝ} (qp : 0 < q) (qu : q ≤ 1) (a : 0 ≤ t) (l : 0 ≤ L)
    (s : StaysX A) (h : ChargeX D A t j L) {M : ℝ}  
    (u : L * m ≤ q ^2 * M)
    {v : tests (Field n)} {C : ℝ} (c : 0 < C) (b : ∀ z, |v.val z| ≤ C)
    (x : Field n) :
    |((A ^ m) v).val x - ((evolveX D t ^ (j*m)) v).val x| ≤
      C * (1 + M * (lifeX D x + j*(m : ℝ)*t*capX D)) * q := by
  let r := q
  let d := r / C
  let T := lifeX D x + j*(m : ℝ)*t*capX D
  have tp : 0 ≤ T := add_nonneg (lifePos D x).le (mul_nonneg (by positivity) (capPos D).le)
  have b' (w : tests (Field n)) (k : ∀ z, |w.val z| ≤ C) :
      ((A ^ m) w).val x - ((evolveX D t ^ (j*m)) w).val x ≤ C*(1+M*T)*r := by
    have dp : 0 < d := div_pos (qp) c
    have e (z : Field n) : |(d • w : tests (Field n)).val z| ≤ r := by
      change |d * w.val z| ≤ r
      rw [abs_mul,abs_of_pos dp]
      exact (mul_le_mul_of_nonneg_left (k z) dp.le).trans_eq (div_mul_cancel₀ _ c.ne')
    have y := iterateCharge D a l s h (v:=d • w) (fun z => (e z).trans (qu))
      (c:=r^2) (w:=d • w) (fun z => add_le_add le_rfl
        (sq_le_sq' (abs_le.mp (e z)).1 (abs_le.mp (e z)).2)) (m) x
    rw [map_smul,map_smul] at y
    have z := (le_add_of_nonneg_right (sq_nonneg _)).trans y
    change d * _ ≤ d * _ + r^2 + L * _ * T at z
    apply le_of_mul_le_mul_left _ dp
    rw [mul_sub,← mul_assoc,← mul_assoc,show d*C = r from div_mul_cancel₀ _ c.ne']
    have l' : L * m * T ≤ r^2 * M * T := mul_le_mul_of_nonneg_right u tp
    linarith
  refine abs_le.mpr ⟨?_, b' v b⟩
  have y := b' (-v) (fun z => by change |-v.val z| ≤ _; rw [abs_neg]; exact b _)
  rw [map_neg,map_neg] at y
  change -((A ^ m) v).val x - -((evolveX D t ^ (j*m)) v).val x ≤ _ at y
  change -(C*(1+M*T)*r) ≤ _
  linarith

end Marked
end
end

/-! Uniform -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable (D : MeshData n)
def unitRate (k : ℕ) := (Real.sqrt k)⁻¹
def runEuler (k : ℕ) (t : ℝ) := evolveX D (t/k) ^ k
def errorX (C t : ℝ) (x : Field n) := C * (1 + 6*t^2 * (lifeX D x + t*capX D))

theorem unitRateLimit : Tendsto unitRate atTop (𝓝 0) :=
  (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop

theorem commonRate (H : FineX D) {k j : ℕ} (a : 0 < k) (b : 0 < j) {t : ℝ} (l : 0 < t)
    {v : tests (Field n)} {C : ℝ} (c : 0 < C) (h : ∀ z, |v.val z| ≤ C) (x : Field n) :
    |(runEuler D k t v).val x - (runEuler D (j*k) t v).val x| ≤
      errorX D C t x * unitRate k := by
  have p : 0 < (k:ℝ) := by exact_mod_cast a
  have r : 0 < unitRate k := by unfold unitRate; positivity
  have e : unitRate k ≤ 1 := inv_le_one_of_one_le₀
    (Real.one_le_sqrt.mpr (by exact_mod_cast a : (1:ℝ) ≤ k))
  let d := t / ((j*k:ℕ):ℝ)
  have u : 0 < d := by unfold d; positivity
  have f : j*d = t/k := by unfold d; rw [Nat.cast_mul]; field_simp
  have g : (j:ℝ)*k*d = t := by unfold d; rw [Nat.cast_mul]; field_simp
  have z : 6*(j*d)^2*k ≤ unitRate k ^2*(6*t^2) := by
    rw [f,unitRate,inv_pow,Real.sq_sqrt p.le]
    exact le_of_eq (by field_simp)
  have i : StaysX (evolveX D (j*d)) := fun _ y => evolveBound D _ y
  have w := compareAll D r e u.le (by positivity) i (refineCharge D u H j) z c h x
  rw [g,f] at w
  exact w

theorem familyRate (H : FineX D) {k : ℕ} (a : 0 < k) {t : ℝ} (l : 0 < t)
    {v : tests (Field n)} {C : ℝ} (c : 0 < C) (h : ∀ z, |v.val z| ≤ C) (x : Field n) :
    |(runEuler D k t v).val x - (flowX D H t v).val x| ≤
      errorX D C t x * unitRate k := by
  have d : Tendsto dyK atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℕ) < 2)
  have g := ((unitRateLimit.comp d).const_mul (errorX D C t x)).const_add
    (errorX D C t x * unitRate k)
  rw [mul_zero,add_zero] at g
  apply le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub (pointLimit D H t v x)).abs) g
  filter_upwards with m
  have p : 0 < dyK m := by unfold dyK; positivity
  have b := commonRate D H a p l c h x
  have e := commonRate D H p a l c h x
  rw [Nat.mul_comm k,abs_sub_comm] at e
  exact (abs_sub_le _ _ _).trans (add_le_add b e)

theorem familyRateStep (H : FineX D) {k : ℕ} (a : 0 < k) {t : ℝ} (l : 0 < t)
    {v : tests (Field n)} {C : ℝ} (c : 0 < C) (h : ∀ z, |v.val z| ≤ C) (x : Field n) :
    |((evolveX D t ^ k) v).val x - (flowX D H (k*t) v).val x| ≤
      errorX D C (k*t) x * unitRate k := by
  have p : 0 < (k:ℝ) := by exact_mod_cast a
  have u := familyRate D H a (mul_pos p l) c h x
  rw [runEuler,mul_div_cancel_left₀ t p.ne'] at u
  exact u

end Marked
end
end

/-! Continuity -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable (D : MeshData n)

theorem powerBound (t : ℝ) (k : ℕ) {v : tests (Field n)} {C : ℝ}
    (b : ∀ x, |v.val x| ≤ C) (x : Field n) : |((evolveX D t ^ k) v).val x| ≤ C := by
  induction k generalizing x with
  | zero => exact b _
  | succ k ih =>
    rw [pow_succ',Module.End.mul_apply]
    exact evolveBound D t (v:=((evolveX D t ^ k) v)) ih x

theorem centerCont : Continuous (centerX D) := by
  have f : Continuous (force (n:=n) D.Γ D.δ D.h) :=
    continuous_pi fun i => (force_diff D.a D.d D.h i).continuous
  have g : Continuous (fieldOf (root D.x D.δ D.K)) := by
    unfold fieldOf mulVec dotProduct
    fun_prop
  unfold centerX mulVec dotProduct
  fun_prop

theorem nextCont (z : Field n) :
    Continuous (fun p : ℝ × Field n => nextX D p.1 p.2 z) := by
  have := centerCont D
  unfold nextX moveX ouPt kickX decayX
  fun_prop

theorem powerCont {v : tests (Field n)} (a : Continuous v.val) (k : ℕ) :
    Continuous (fun p : ℝ × Field n => ((evolveX D p.1 ^ k) v).val p.2) := by
  have := gaussian_prob n
  obtain ⟨C,_,b⟩ := testCapX v
  induction k with
  | zero => exact a.comp continuous_snd
  | succ k ih =>
    simp only [pow_succ',Module.End.mul_apply,evolveVal]
    refine continuous_of_dominated (F:=fun (p : ℝ × Field n) z =>
      ((evolveX D p.1 ^ k) v).val (nextX D p.1 p.2 z)) (μ:=gaussian n) (bound:=fun _ => C)
      (fun p => (nextInt D p.1 p.2 ((evolveX D p.1 ^ k) v)).1) ?_ (integrable_const _) ?_
    · exact fun p => ae_of_all _ fun z => (Real.norm_eq_abs _).le.trans
        (powerBound D p.1 k b (nextX D p.1 p.2 z))
    · exact ae_of_all _ fun z => ih.comp (continuous_fst.prodMk (nextCont D z))

theorem errorCont (C : ℝ) : Continuous (fun p : ℝ × Field n => errorX D C p.1 p.2) := by
  unfold errorX lifeX sqX dotProduct
  fun_prop

theorem localXCont {E : Type} [TopologicalSpace E] {f r : E → ℝ} {g : ℕ → E → ℝ}
    (a : Continuous r) (b : ∀ k, Continuous (g k)) {x : E}
    (m : ∀ᶠ y in 𝓝 x, ∀ k, 0 < k → |g k y - f y| ≤ r y * unitRate k) :
    ContinuousAt f x := by
  apply continuousAt_of_locally_uniform_approx_of_continuousAt
  intro u l
  obtain ⟨ε,e,w⟩ := Metric.mem_uniformity_dist.mp l
  have t := unitRateLimit.const_mul (r x)
  rw [mul_zero] at t
  obtain ⟨k,h,q⟩ := (eventually_gt_atTop 0 |>.and (t.eventually (gt_mem_nhds e))).exists
  have d : ∀ᶠ y in 𝓝 x, r y * unitRate k < ε :=
    ((a.mul_const (unitRate k)).continuousAt (x:=x)).eventually (gt_mem_nhds q)
  refine ⟨_,m.and d,g k,(b k).continuousAt,?_⟩
  intro y h'
  apply w
  rw [dist_comm,Real.dist_eq]
  exact (h'.1 k h).trans_lt h'.2

theorem flowCont (H : FineX D) {v : tests (Field n)} (a : Continuous v.val)
    {t : ℝ} (p : 0 < t) (x : Field n) :
    ContinuousAt (fun z : ℝ × Field n => (flowX D H z.1 v).val z.2) (t,x) := by
  obtain ⟨C,c,b⟩ := testCapX v
  refine localXCont (x:=(t,x)) (f:=fun z : ℝ × Field n => (flowX D H z.1 v).val z.2) (errorCont D C) (g:=fun k z => (runEuler D k z.1 v).val z.2) ?_ ?_
  · intro k
    have m : Continuous (fun z : ℝ × Field n => (z.1/(k:ℝ),z.2)) :=
      (continuous_fst.div_const _).prodMk continuous_snd
    have q := (powerCont D a k).comp m
    simpa only [Function.comp_def,runEuler] using q
  · have d : ∀ᶠ z : ℝ × Field n in 𝓝 (t,x), 0 < z.1 :=
      continuous_fst.continuousAt.eventually (lt_mem_nhds p)
    filter_upwards [d] with z l
    intro k h
    exact familyRate D H h (t:=z.1) l c b z.2

end Marked
end
end

/-! Slotted -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable (D : MeshData n)
def tickX (h t : ℝ) := ⌊t/h⌋₊
theorem tickTop {d : ℕ → ℝ} (a : ∀ m, 0 < d m) (l : Tendsto d atTop (𝓝 0)) {t : ℝ} (p : 0 < t) :
    Tendsto (fun m => tickX (d m) t) atTop atTop :=
  tendsto_nat_floor_atTop.comp (f:=fun m => t/d m) (by
    apply tendsto_atTop.mpr
    intro y
    have r := l.const_mul y
    rw [mul_zero] at r
    filter_upwards [r.eventually (gt_mem_nhds p)] with m h
    exact (le_div_iff₀ (a m)).mpr (le_of_lt h))

theorem tickClock {d : ℕ → ℝ} (a : ∀ m, 0 < d m) (l : Tendsto d atTop (𝓝 0)) {t : ℝ} (p : 0 < t) :
    Tendsto (fun m => tickX (d m) t * d m) atTop (𝓝 t) := by
  have h := (tendsto_const_nhds (x:=t)).sub l
  rw [sub_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
  · intro m
    have q := (div_lt_iff₀ (a m)).mp (Nat.lt_floor_add_one (t/d m))
    unfold tickX
    linarith
  · intro m
    exact (le_div_iff₀ (a m)).mp (Nat.floor_le (div_pos p (a m)).le)

theorem slotLimit (H : FineX D) {d : ℕ → ℝ} (a : ∀ m, 0 < d m) (l : Tendsto d atTop (𝓝 0))
    {t : ℝ} (p : 0 < t) {v : tests (Field n)} (b : Continuous v.val) (x : Field n) :
    Tendsto (fun m => ((evolveX D (d m) ^ tickX (d m) t) v).val x)
      atTop (𝓝 ((flowX D H t v).val x)) := by
  obtain ⟨C,c,h⟩ := testCapX v
  have r := (tickClock a l p).prodMk_nhds (tendsto_const_nhds (x:=x))
  have e := ((errorCont D C).continuousAt.tendsto.comp r).mul (unitRateLimit.comp (tickTop a l p))
  rw [mul_zero] at e
  have w := (flowCont D H b p x).tendsto.comp r
  have g : Tendsto (fun m => ((evolveX D (d m) ^ tickX (d m) t) v).val x -
      (flowX D H (tickX (d m) t * d m) v).val x) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ e
    filter_upwards [(tickTop a l p).eventually (eventually_gt_atTop 0)] with m z
    rw [sub_zero,Real.norm_eq_abs]
    exact familyRateStep D H z (a m) c h _
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using g.add w

end Marked
end
end

/-! ClockLimit -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable (D : MeshData n)
def slotX (h : ℝ) (v : tests (Field n)) (x : Field n) (t : ℝ) :=
  ((evolveX D h ^ tickX h t) v).val x

theorem slotMeas (h : ℝ) (v : tests (Field n)) (x : Field n) :
    Measurable (slotX D h v x) := by
  have m : Measurable (tickX h) := (Nat.floor_mono (R:=ℝ)).measurable.comp (measurable_id.div_const h)
  exact (measurable_of_countable (fun k : ℕ => ((evolveX D h ^ k) v).val x)).comp m

theorem averageLimit (H : FineX D) {d : ℕ → ℝ} (a : ∀ m, 0 < d m) (l : Tendsto d atTop (𝓝 0))
    {v : tests (Field n)} (b : Continuous v.val) (x : Field n) :
    Tendsto (fun m => ∫ t, slotX D (d m) v x t ∂gaps) atTop
      (𝓝 ((averagedOp (stationaryX D H) v).val x)) := by
  have := gap_probability
  obtain ⟨C,_,q⟩ := testCapX v
  apply tendsto_integral_of_dominated_convergence
    (f:=fun t => (flowX D H t v).val x) (F:=fun m => slotX D (d m) v x)
    (μ:=gaps) (fun _ => C) (fun m => (slotMeas D (d m) v x).aestronglyMeasurable)
    (integrable_const _)
  · exact fun m => ae_of_all _ fun t => (Real.norm_eq_abs _).le.trans
      (powerBound D (d m) (tickX (d m) t) q x)
  · filter_upwards [gap_positive] with t p
    exact slotLimit D H a l p b x

end Marked
end
end


#check Marked.decayAdd
#print axioms Marked.decayAdd
#check Marked.circleAdd
#print axioms Marked.circleAdd
#check Marked.moveAdd
#print axioms Marked.moveAdd
#check Marked.frozenBound
#print axioms Marked.frozenBound
#check Marked.frozenAdd
#print axioms Marked.frozenAdd
#check Marked.nextJumpFrom
#print axioms Marked.nextJumpFrom
#check Marked.frozenCompare
#print axioms Marked.frozenCompare
#check Marked.refineCharge
#print axioms Marked.refineCharge
#check Marked.compareAll
#print axioms Marked.compareAll
#check Marked.unitRateLimit
#print axioms Marked.unitRateLimit
#check Marked.commonRate
#print axioms Marked.commonRate
#check Marked.familyRate
#print axioms Marked.familyRate
#check Marked.familyRateStep
#print axioms Marked.familyRateStep
#check Marked.powerBound
#print axioms Marked.powerBound
#check Marked.centerCont
#print axioms Marked.centerCont
#check Marked.nextCont
#print axioms Marked.nextCont
#check Marked.powerCont
#print axioms Marked.powerCont
#check Marked.errorCont
#print axioms Marked.errorCont
#check Marked.localXCont
#print axioms Marked.localXCont
#check Marked.flowCont
#print axioms Marked.flowCont
#check Marked.tickTop
#print axioms Marked.tickTop
#check Marked.tickClock
#print axioms Marked.tickClock
#check Marked.slotLimit
#print axioms Marked.slotLimit
#check Marked.slotMeas
#print axioms Marked.slotMeas
#check Marked.averageLimit
#print axioms Marked.averageLimit
