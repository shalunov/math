module
public import PosteriorEuler


/-! Iteration -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable (D : MeshData n)

theorem evolveMajor {t : ℝ} (a : 0 ≤ t) {v w : tests (Field n)} {b c : ℝ} (p : 0 ≤ b)
    (h : ∀ x, v.val x ≤ w.val x + b * (lifeX D x + c)) (x : Field n) :
    (evolveX D t v).val x ≤ (evolveX D t w).val x +
      b * (lifeX D x + (t * capX D + c)) := by
  have := gaussian_prob n
  have i := nextInt D t x w
  have k := ((nextSquare D a x).1.fun_add (integrable_const (capX D))).fun_add (integrable_const c)
  have z := integral_mono (nextInt D t x v) (i.fun_add (k.const_mul b))
    (fun y => h (nextX D t x y))
  rw [integral_add i (k.const_mul _),integral_const_mul,
    integral_add ((nextSquare D a x).1.fun_add (integrable_const _)) (integrable_const _),
    integral_add (nextSquare D a x).1 (integrable_const _)] at z
  simp only [integral_const,probReal_univ,one_smul] at z
  refine z.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ p))
  unfold lifeX
  linarith [(nextSquare D a x).2]

theorem powerMajor {t : ℝ} (a : 0 ≤ t) {v w : tests (Field n)} {b c : ℝ} (p : 0 ≤ b)
    (h : ∀ x, v.val x ≤ w.val x + b * (lifeX D x + c)) (j : ℕ) (x : Field n) :
    ((evolveX D t^j) v).val x ≤ ((evolveX D t^j) w).val x +
      b * (lifeX D x + (j*t * capX D + c)) := by
  induction j generalizing x with
  | zero => simpa using h x
  | succ j ih =>
    rw [pow_succ',Module.End.mul_apply,Module.End.mul_apply]
    convert evolveMajor D a p ih x using 2
    push_cast
    ring

theorem lifePos (x : Field n) : 0 < lifeX D x := add_pos_of_nonneg_of_pos (sqNN x) (capPos D)

abbrev MoveOp (n : ℕ) := Module.End ℝ (tests (Field n))

def ChargeX (A : MoveOp n) (t : ℝ) (j : ℕ) (L : ℝ) :=
  ∀ v : tests (Field n), (∀ x, |v.val x| ≤ 1) → ∀ x,
    upX ((A v).val x) ≤ ((evolveX D t^j) (liftedX v)).val x + L * lifeX D x

def StaysX (A : MoveOp n) :=
  ∀ v : tests (Field n), (∀ x, |v.val x| ≤ 1) → ∀ x, |(A v).val x| ≤ 1

theorem staysPow {A : MoveOp n} (h : StaysX A) (k : ℕ) : StaysX (A^k) := by
  induction k with
  | zero => simp [StaysX]
  | succ k ih =>
    intro v b
    rw [pow_succ',Module.End.mul_apply]
    exact h _ (ih v b)

theorem iterateCharge {A : MoveOp n} {t L : ℝ} {j : ℕ} (a : 0 ≤ t) (l : 0 ≤ L)
    (s : StaysX A) (h : ChargeX D A t j L)
    {v : tests (Field n)} (b : ∀ z, |v.val z| ≤ 1) {c : ℝ} 
    {w : tests (Field n)} (e : ∀ x, upX (v.val x) ≤ w.val x + c)
    (k : ℕ) (x : Field n) :
    upX (((A^k) v).val x) ≤ ((evolveX D t ^ (j*k)) w).val x + c +
      L * k * (lifeX D x + (j*k*t*capX D)) := by
  let w' := w + c • constTest (Field n)
  have g (r : ℕ) (y : Field n) :
      ((evolveX D t ^ r) w').val y = ((evolveX D t ^ r) w).val y + c := by
    have := gaussian_prob n
    have u : evolveX D t (constTest _) = constTest _ := by
      apply Subtype.ext
      funext z
      rw [evolveVal]
      simp [constTest]
    unfold w'
    rw [map_add,map_smul,unitPow u]
    change _ + c * (1:ℝ) = _
    rw [mul_one]
  simp_rw [← g]
  induction k generalizing x with
  | zero =>
    simp only [mul_zero,pow_zero,Module.End.one_apply,Nat.cast_zero,zero_mul,add_zero]
    exact (e x).trans_eq (g 0 x).symm
  | succ k ih =>
    rw [pow_succ',Module.End.mul_apply,Nat.mul_succ,add_comm (j*k),pow_add,Module.End.mul_apply]
    refine (h _ (staysPow s k v b) x).trans ?_
    have y := powerMajor D a (v:=liftedX ((A^k) v)) (w:=(evolveX D t ^ (j*k)) w')
      (b:=L*k) (c:=j*k*t*capX D) (by positivity) ih j x
    apply (add_le_add_left y _).trans
    push_cast
    nlinarith only [mul_nonneg l (show 0 ≤ (j:ℝ)*(k+1)*t*capX D from
      mul_nonneg (by positivity) (capPos D).le)]

end Marked
end
end

/-! Rates -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable (D : MeshData n)
def dyK (m : ℕ) := (2:ℕ)^m
def meshX (t : ℝ) (m : ℕ) := t / (dyK m : ℝ)
def rateX (m : ℕ) := ((3:ℝ)/4)^m
theorem dyPos (m : ℕ) : 0 < (dyK m : ℝ) := by unfold dyK; positivity
theorem ratePos (m : ℕ) : 0 < rateX m := by unfold rateX; positivity
theorem rateLe (m : ℕ) : rateX m ≤ 1 :=
  pow_le_one₀ (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)
theorem rateMesh (m : ℕ) : (1:ℝ) / dyK m ≤ rateX m ^2 := by
  rw [rateX,pow_right_comm,dyK,Nat.cast_pow,Nat.cast_ofNat,← one_pow m (M:=ℝ),← div_pow]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
theorem meshDouble (t : ℝ) (m : ℕ) : meshX t (m+1) + meshX t (m+1) = meshX t m := by
  simp only [meshX,dyK,pow_succ,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  ring

theorem compareRate {A : MoveOp n} {t L : ℝ} {j : ℕ} {m : ℕ} (a : 0 ≤ t) (l : 0 ≤ L)
    (s : StaysX A) (h : ChargeX D A t j L) {M : ℝ}  
    (u : L * dyK m ≤ rateX m ^2 * M)
    {v : tests (Field n)} {C : ℝ} (c : 0 < C) (b : ∀ z, |v.val z| ≤ C)
    (x : Field n) :
    |((A ^ dyK m) v).val x - ((evolveX D t ^ (j*dyK m)) v).val x| ≤
      C * (1 + M * (lifeX D x + j*(dyK m : ℝ)*t*capX D)) * rateX m := by
  let r := rateX m
  let d := r / C
  let T := lifeX D x + j*(dyK m : ℝ)*t*capX D
  have tp : 0 ≤ T := add_nonneg (lifePos D x).le (mul_nonneg (by positivity) (capPos D).le)
  have b' (w : tests (Field n)) (k : ∀ z, |w.val z| ≤ C) :
      ((A ^ dyK m) w).val x - ((evolveX D t ^ (j*dyK m)) w).val x ≤ C*(1+M*T)*r := by
    have dp : 0 < d := div_pos (ratePos m) c
    have e (z : Field n) : |(d • w : tests (Field n)).val z| ≤ r := by
      change |d * w.val z| ≤ r
      rw [abs_mul,abs_of_pos dp]
      exact (mul_le_mul_of_nonneg_left (k z) dp.le).trans_eq (div_mul_cancel₀ _ c.ne')
    have y := iterateCharge D a l s h (v:=d • w) (fun z => (e z).trans (rateLe m))
      (c:=r^2) (w:=d • w) (fun z => add_le_add le_rfl
        (sq_le_sq' (abs_le.mp (e z)).1 (abs_le.mp (e z)).2)) (dyK m) x
    rw [map_smul,map_smul] at y
    have z := (le_add_of_nonneg_right (sq_nonneg _)).trans y
    change d * _ ≤ d * _ + r^2 + L * _ * T at z
    apply le_of_mul_le_mul_left _ dp
    rw [mul_sub,← mul_assoc,← mul_assoc,show d*C = r from div_mul_cancel₀ _ c.ne']
    have l' : L * dyK m * T ≤ r^2 * M * T := mul_le_mul_of_nonneg_right u tp
    linarith
  refine abs_le.mpr ⟨?_, b' v b⟩
  have y := b' (-v) (fun z => by change |-v.val z| ≤ _; rw [abs_neg]; exact b _)
  rw [map_neg,map_neg] at y
  change -((A ^ dyK m) v).val x - -((evolveX D t ^ (j*dyK m)) v).val x ≤ _ at y
  change -(C*(1+M*T)*r) ≤ _
  linarith

end Marked
end
end

/-! FiniteRate -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable (D : MeshData n)

def dyEuler (t : ℝ) (m : ℕ) := evolveX D (meshX t m) ^ dyK m

theorem meshBudget {t : ℝ} (_a : 0 ≤ t) (m : ℕ) :
    meshX t m ^ 2 * (dyK m : ℝ) ≤ rateX m ^ 2 * t^2 := by
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (rateMesh m) (sq_nonneg t))
  have p := dyPos m
  unfold meshX
  field_simp

theorem meshTotal (t : ℝ) (m : ℕ) : (dyK m : ℝ) * meshX t m = t :=
  mul_div_cancel₀ _ (dyPos m).ne'

theorem dyNext (H : FineX D) {t : ℝ} (a : 0 < t) (m : ℕ)
    {v : tests (Field n)} {C : ℝ} (c : 0 < C) (b : ∀ z, |v.val z| ≤ C) (x : Field n) :
    |(dyEuler D t m v).val x - (dyEuler D t (m+1) v).val x| ≤
      C * (1 + 3*t^2 * (lifeX D x + t*capX D)) * rateX m := by
  let r := meshX t (m+1)
  have p : 0 < r := div_pos a (dyPos _)
  have f : r+r = meshX t m := meshDouble t m
  have g : 12*r^2 * (dyK m : ℝ) ≤ rateX m ^ 2 * (3*t^2) := by
    have z := meshBudget a.le m
    rw [← f] at z
    linarith
  have e : StaysX (evolveX D (r+r)) := fun _ h => evolveBound D _ h
  have z := compareRate D p.le (by positivity) e (j:=2) (fun _ h => splitCost D p H h) g c b x
  have q : (2:ℕ) * dyK m = dyK (m+1) := by unfold dyK; rw [pow_succ']
  have k : (↑(2:ℕ) : ℝ) * dyK m * r = t := by
    rw [← Nat.cast_mul,q]
    exact meshTotal _ _
  rw [q,k,f] at z
  exact z

theorem dyCompare {t : ℝ} (a : 0 < t) (m : ℕ) (h : 4 * capX D * meshX t m ≤ 1)
    {v : tests (Field n)} {C : ℝ} (c : 0 < C) (b : ∀ z, |v.val z| ≤ C) (x : Field n) :
    |((refreshFamily D (dyK m)).U t v).val x - (dyEuler D t m v).val x| ≤
      C * (1 + (48*capX D^2*t^2) * (lifeX D x + t*capX D)) * rateX m := by
  let r := meshX t m
  have p : 0 < r := div_pos a (dyPos _)
  have e : StaysX (refreshed D r) := fun _ g => refreshBound D _ _ g
  have l : ChargeX D (refreshed D r) r 1 (3*(4*capX D*r)^2) := by
    intro w g y
    rw [pow_one]
    exact (refreshCost D p h g y).trans (add_le_add le_rfl (le_mul_of_one_le_right
      (by positivity) ((capOne D).trans (le_add_of_nonneg_left (sqNN _)))))
  have f : 3*(4*capX D*r)^2 * dyK m ≤ rateX m ^2 * (48*capX D^2*t^2) := by
    unfold r
    linarith only [mul_le_mul_of_nonneg_left (meshBudget a.le m) (sq_nonneg (capX D))]
  have z := compareRate D p.le (by positivity) e l f c b x
  rw [one_mul,Nat.cast_one,one_mul,meshTotal] at z
  exact z

end Marked
end
end

/-! PointLimit -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable (D : MeshData n)
def longX (t : ℝ) (v : tests (Field n)) (x : Field n) :=
  limUnder atTop (fun m => (dyEuler D t m v).val x)

theorem stepStatic {t : ℝ} (h : t ≤ 0) (s x z : Field n) : moveX t s x z = x := by
  simp [moveExpand,kickX,decayX,max_eq_right h]

theorem fullStatic {t : ℝ} (h : t ≤ 0) :
    evolveX D t = 1 ∧ refreshed D t = 1 := by
  have := gaussian_prob n
  constructor
  · apply LinearMap.ext
    intro v
    apply Subtype.ext
    funext x
    rw [evolveVal]
    simp [nextX,stepStatic h]
  · apply LinearMap.ext
    intro v
    apply Subtype.ext
    funext x
    change (∑ b, draw D x b * ∫ z, v.val (moveX t (atomX D b) x z) ∂gaussian n) = v.val x
    simp [stepStatic h,← Finset.sum_mul,draw_sum]

theorem testCapX {E : Type} [MeasurableSpace E] (v : tests E) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, |v.val x| ≤ C := by
  obtain ⟨_,C,b⟩ := v.property
  exact ⟨max 1 C,zero_lt_one.trans_le (le_max_left _ _),fun x => (b x).trans (le_max_right _ _)⟩

theorem meshZero (t : ℝ) : Tendsto (meshX t) atTop (𝓝 0) := by
  have a : Tendsto (fun m => (dyK m : ℝ)) atTop atTop := by
    simp only [dyK,Nat.cast_pow,Nat.cast_ofNat]
    exact tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  exact tendsto_const_nhds.div_atTop a

theorem pointLimit (H : FineX D) (t : ℝ) (v : tests (Field n)) (x : Field n) :
    Tendsto (fun m => (dyEuler D t m v).val x) atTop (𝓝 (longX D t v x)) := by
  have a : CauchySeq (fun m => (dyEuler D t m v).val x) := by
    rcases le_or_gt t 0 with h|h
    · have l (m : ℕ) : dyEuler D t m = 1 := by
        rw [dyEuler,meshX,(fullStatic D (div_nonpos_of_nonpos_of_nonneg h (dyPos m).le)).1,one_pow]
      simp_rw [l]
      exact cauchySeq_const _
    obtain ⟨C,c,b⟩ := testCapX v
    apply cauchySeq_of_le_geometric (3/4)
      (C * (1 + 3*t^2 * (lifeX D x + t*capX D))) (by norm_num)
    intro m
    rw [Real.dist_eq]
    exact dyNext D H h m c b x
  obtain ⟨y,r⟩ := cauchySeq_tendsto_of_complete a
  unfold longX
  rw [r.limUnder_eq]
  exact r

theorem refreshLimit (H : FineX D) (t : ℝ) (v : tests (Field n)) (x : Field n) :
    Tendsto (fun m => ((refreshFamily D (dyK m)).U t v).val x) atTop (𝓝 (longX D t v x)) := by
  have b := pointLimit D H t v x
  rcases le_or_gt t 0 with a|a
  · apply b.congr'
    filter_upwards with m
    change (((evolveX D (meshX t m)) ^ dyK m) v).val x =
      (((refreshed D (meshX t m)) ^ dyK m) v).val x
    have j : meshX t m ≤ 0 := div_nonpos_of_nonpos_of_nonneg a (dyPos m).le
    rw [(fullStatic D j).1,(fullStatic D j).2]
  obtain ⟨C,c,q⟩ := testCapX v
  have i : Tendsto rateX atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)
  let A := C * (1 + (48*capX D^2*t^2) * (lifeX D x + t*capX D))
  have e := (meshZero t).const_mul (4*capX D)
  rw [mul_zero] at e
  have r : Tendsto (fun m => ((refreshFamily D (dyK m)).U t v).val x -
      (dyEuler D t m v).val x) atTop (𝓝 0) := by
    have j := i.const_mul A
    rw [mul_zero] at j
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ j
    filter_upwards [e.eventually (gt_mem_nhds zero_lt_one)] with m h
    rw [sub_zero,Real.norm_eq_abs]
    exact dyCompare D a m (le_of_lt h) c q x
  simpa only [sub_add_cancel,zero_add] using r.add b

end Marked
end
end

/-! Stationary -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable (D : MeshData n) (H : FineX D)
include H

theorem limitJoint (v : tests (Field n)) :
    Measurable (fun z : Field n × ℝ => longX D z.2 v z.1) :=
  measurable_of_tendsto_metrizable (fun m => (refreshFamily D (dyK m)).joint v)
    (tendsto_pi_nhds.mpr fun _ => refreshLimit D H _ _ _)

theorem longBound {v : tests (Field n)} {C : ℝ} (h : ∀ x, |v.val x| ≤ C) (t : ℝ)
    (x : Field n) : |longX D t v x| ≤ C :=
  le_of_tendsto ((refreshLimit D H t v x).abs)
    (Eventually.of_forall fun m => action_bound (refreshFamily D (dyK m)) v h _ _)

theorem longMem (v : tests (Field n)) (t : ℝ) : longX D t v ∈ tests (Field n) := by
  obtain ⟨_,C,b⟩ := v.property
  change Measurable (longX D t v) ∧ ∃ R : ℝ, ∀ x, |longX D t v x| ≤ R
  refine ⟨?_, C, longBound D H (v:=v) b t⟩
  exact measurable_of_tendsto_metrizable
    (fun m => ((refreshFamily D (dyK m)).U t v).property.1)
    (tendsto_pi_nhds.mpr (refreshLimit D H t v))

def flowX (D : MeshData n) (H : FineX D) (t : ℝ) : MoveOp n where
  toFun v := ⟨longX D t v,longMem D H v t⟩
  map_add' v w := by
    apply Subtype.ext
    funext x
    change longX D t (v+w) x = longX D t v x + longX D t w x
    apply tendsto_nhds_unique (pointLimit D H t (v+w) x)
    simp only [map_add]
    exact (pointLimit D H t v x).add (pointLimit D H t w x)
  map_smul' r v := by
    apply Subtype.ext
    funext x
    change longX D t (r • v) x = r * longX D t v x
    apply tendsto_nhds_unique (pointLimit D H t (r • v) x)
    simp only [map_smul]
    exact (pointLimit D H t v x).const_mul r

theorem flowMono (t : ℝ) : Monotone (flowX D H t) := by
  intro v w h x
  exact le_of_tendsto_of_tendsto (refreshLimit D H t v x) (refreshLimit D H t w x)
    (Eventually.of_forall fun m => (refreshFamily D (dyK m)).mono t h x)

theorem flowUnit (t : ℝ) : flowX D H t (constTest _) = constTest _ := by
  apply Subtype.ext
  funext x
  apply tendsto_nhds_unique (refreshLimit D H t (constTest _) x)
  simp_rw [Family.unit]
  exact tendsto_const_nhds

theorem innerLimit (t : ℝ) (v w : tests (Field n)) :
    Tendsto (fun m => innerTest (lawX D) v ((refreshFamily D (dyK m)).U t w)) atTop
      (𝓝 (innerTest (lawX D) v (flowX D H t w))) := by
  have := lawX_prob D
  obtain ⟨_,A,b⟩ := v.property
  obtain ⟨_,B,k⟩ := w.property
  apply tendsto_integral_of_dominated_convergence (fun _ => A*B)
    (fun m => (inner_integrable (lawX D) v ((refreshFamily D (dyK m)).U t w)).1)
    (integrable_const _)
  · intro m
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (b x) (action_bound (refreshFamily D (dyK m)) w k t x) (abs_nonneg _) ((abs_nonneg _).trans (b x))
  · exact ae_of_all _ fun x => (refreshLimit D H t w x).const_mul (v.val x)

theorem flowBalanced (t : ℝ) : balanced (lawX D) (flowX D H t) := by
  intro v w
  rw [inner_comm _ _ w]
  apply tendsto_nhds_unique (innerLimit D H t v w)
  apply (innerLimit D H t w v).congr'
  filter_upwards with m
  rw [(refreshFamily D (dyK m)).symm t w v,inner_comm]

def stationaryX (D : MeshData n) (H : FineX D) : Family (lawX D) where
  U := flowX D H
  mono := flowMono D H
  unit := flowUnit D H
  joint := limitJoint D H
  symm := flowBalanced D H

theorem stationaryLaw (t : ℝ) (v : tests (Field n)) :
    (∫ x, ((stationaryX D H).U t v).val x ∂lawX D) = ∫ x, v.val x ∂lawX D := by
  have := lawX_prob D
  exact symmetricMean (flowBalanced D H t) (flowUnit D H t) v

theorem stationaryEuler (t : ℝ) (v : tests (Field n)) (x : Field n) :
    Tendsto (fun m => ((evolveX D (t / dyK m) ^ dyK m) v).val x) atTop
      (𝓝 (((stationaryX D H).U t v).val x)) := pointLimit D H t v x

end Marked
end
end


#check Marked.evolveMajor
#print axioms Marked.evolveMajor
#check Marked.powerMajor
#print axioms Marked.powerMajor
#check Marked.lifePos
#print axioms Marked.lifePos
#check Marked.staysPow
#print axioms Marked.staysPow
#check Marked.iterateCharge
#print axioms Marked.iterateCharge
#check Marked.dyPos
#print axioms Marked.dyPos
#check Marked.ratePos
#print axioms Marked.ratePos
#check Marked.rateLe
#print axioms Marked.rateLe
#check Marked.rateMesh
#print axioms Marked.rateMesh
#check Marked.meshDouble
#print axioms Marked.meshDouble
#check Marked.compareRate
#print axioms Marked.compareRate
#check Marked.meshBudget
#print axioms Marked.meshBudget
#check Marked.meshTotal
#print axioms Marked.meshTotal
#check Marked.dyNext
#print axioms Marked.dyNext
#check Marked.dyCompare
#print axioms Marked.dyCompare
#check Marked.stepStatic
#print axioms Marked.stepStatic
#check Marked.fullStatic
#print axioms Marked.fullStatic
#check Marked.testCapX
#print axioms Marked.testCapX
#check Marked.meshZero
#print axioms Marked.meshZero
#check Marked.pointLimit
#print axioms Marked.pointLimit
#check Marked.refreshLimit
#print axioms Marked.refreshLimit
#check Marked.limitJoint
#print axioms Marked.limitJoint
#check Marked.longBound
#print axioms Marked.longBound
#check Marked.longMem
#print axioms Marked.longMem
#check Marked.flowMono
#print axioms Marked.flowMono
#check Marked.flowUnit
#print axioms Marked.flowUnit
#check Marked.innerLimit
#print axioms Marked.innerLimit
#check Marked.flowBalanced
#print axioms Marked.flowBalanced
#check Marked.stationaryLaw
#print axioms Marked.stationaryLaw
#check Marked.stationaryEuler
#print axioms Marked.stationaryEuler
