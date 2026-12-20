module
public import PosteriorDrift


/-! WhiteMoments -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

open Real
theorem whiteExpInt (s : Field n) :
    Integrable (fun z => exp (∑ i, s i * z i)) (gaussian n) :=
  (gaussian_int _).mpr (white_mgf s).1

theorem whiteSquareInt (n : ℕ) : Integrable (sqX (n:=n)) (gaussian n) := by
  have l (i : Fin (n+1)) (a : ℝ) :
      Integrable (fun z => exp (a * z i)) (gaussian n) := by
    simpa [Pi.single_apply] using whiteExpInt (n:=n) (Pi.single i a)
  simp_rw [show sqX (n:=n) = fun z => ∑ i, z i^2 from funext sqExpand]
  apply integrable_finsetSum
  intro i _
  apply ((l i 2).fun_add (l i (-2))).mono' (((measurable_pi_apply i).pow_const 2).aestronglyMeasurable)
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have h (x : ℝ) (p : 0 ≤ x) : x^2 ≤ exp (2*x) := by
    rw [two_mul,exp_add,← sq]
    exact pow_le_pow_left₀ p (by linarith [add_one_le_exp x]) _
  rcases le_total 0 (z i) with a|a
  · exact (h _ a).trans (le_add_of_nonneg_right (exp_pos _).le)
  · have r := h (-(z i)) (by linarith)
    rw [neg_sq,mul_neg,← neg_mul] at r
    exact r.trans (le_add_of_nonneg_left (exp_pos _).le)

theorem oddWhite {f : Field n → ℝ} (a : ∀ z, f (-z) = -f z) :
    (∫ z, f z ∂gaussian n) = 0 := by
  have b (z : Field n) : white (-z) = white z := by simp [white,gauss]
  rw [gaussian_eval]
  have l := integral_neg_eq_self (fun z => white z * f z) volume
  simp only [b,a,mul_neg,integral_neg] at l
  linarith

def whiteMoment (n : ℕ) := ∫ z, sqX z ∂gaussian n

theorem whiteNN (n : ℕ) : 0 ≤ whiteMoment n := integral_nonneg sqNN

theorem squareAffine (u : Field n) (r : ℝ) :
    Integrable (fun z => sqX (u + r • z)) (gaussian n) ∧
    (∫ z, sqX (u + r • z) ∂gaussian n) = sqX u + r^2 * whiteMoment n := by
  have := gaussian_prob n
  let f := fun z => 2 * (u ⬝ᵥ (r • z))
  have l (z : Field n) : sqX (u + r • z) = sqX u + r^2 * sqX z + f z := by
    simp only [sqX,f,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
      smul_eq_mul,dotProduct_comm z u]
    ring
  have i : Integrable f (gaussian n) := by
    apply ((integrable_const (sqX u)).fun_add ((whiteSquareInt n).const_mul (r^2))).mono'
      (by unfold f dotProduct; fun_prop)
    filter_upwards with z
    have h := sqNN (u + r • -z)
    rw [l] at h
    have m : sqX (-z) = sqX z := by simp [sqExpand]
    have b : f (-z) = -f z := by simp [f]
    rw [m,b] at h
    have k := sqNN (u + r • z)
    rw [l] at k
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have j := (integrable_const (μ:=gaussian n) (sqX u)).fun_add ((whiteSquareInt n).const_mul (r^2))
  simp_rw [l]
  refine ⟨j.fun_add i,?_⟩
  rw [integral_add j i,integral_add (integrable_const _) ((whiteSquareInt n).const_mul _),
    integral_const_mul,oddWhite (f:=f) (by intro z; simp [f])]
  simp [whiteMoment]

end Marked
end
end

/-! Cap -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable (D : MeshData n)

def capX := 1 + ∑ b, sqX (atomX D b) + 2*whiteMoment n

theorem capOne : 1 ≤ capX D := by
  have a : 0 ≤ ∑ b, sqX (atomX D b) := sum_nonneg fun _ _ => sqNN _
  unfold capX
  linarith [whiteNN n]

theorem capPos : 0 < capX D := zero_lt_one.trans_le (capOne D)

theorem atomCap (b : Spins n) : sqX (atomX D b) + 2 * whiteMoment n ≤ capX D := by
  have t := single_le_sum (f:=fun a => sqX (atomX D a)) (fun _ _ => sqNN _) (mem_univ b)
  unfold capX
  linarith

theorem centerCap (x : Field n) : sqX (centerX D x) + 2 * whiteMoment n ≤ capX D := by
  let v := centerX D x
  have s : ∑ b, draw D x b * (atomX D b ⬝ᵥ v) = sqX v := by
    simp only [dotProduct,Finset.mul_sum,← mul_assoc]
    rw [sum_comm]
    simp only [← Finset.sum_mul,← centerAvg]
    rfl
  have t (b : Spins n) :
      2 * (atomX D b ⬝ᵥ v) ≤ capX D - 2 * whiteMoment n + sqX v := by
    have a := sqNN (atomX D b - v)
    rw [sqSub] at a
    linarith [atomCap D b]
  have d := sum_le_sum (s:=univ) fun b _ => mul_le_mul_of_nonneg_left (t b) (draw_pos D x b).le
  simp only [mul_left_comm (draw D x _) 2,← Finset.mul_sum,← Finset.sum_mul,s,draw_sum] at d
  change sqX v + _ ≤ _
  linarith

theorem subSqLe (u v : Field n) : sqX (u-v) ≤ 2 * (sqX u + sqX v) := by
  have a := sqNN (u - -v)
  rw [sqSub,dotProduct_neg,show sqX (-v) = sqX v by simp [sqExpand]] at a
  rw [sqSub]
  linarith

theorem atomDelta (x : Field n) (b a : Spins n) :
    |(atomX D b - centerX D x) ⬝ᵥ (atomX D a - centerX D x)| ≤ 4 * capX D := by
  have d (c : Spins n) : sqX (atomX D c - centerX D x) ≤ 4 * capX D := by
    linarith [subSqLe (atomX D c) (centerX D x),centerCap D x,atomCap D c,whiteNN n]
  let v := atomX D b - centerX D x
  let w := atomX D a - centerX D x
  have h := sqNN (v-w)
  have k := sqNN (v- -w)
  rw [sqSub] at h k
  rw [dotProduct_neg,show sqX (-w) = sqX w by simp [sqExpand]] at k
  have hv : sqX v ≤ _ := d b
  have hw : sqX w ≤ _ := d a
  change |v ⬝ᵥ w| ≤ _
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem decayShort {t : ℝ} (a : 0 ≤ t) : 1-decayX t ≤ t := by
  rw [decayX,max_eq_left a]
  linarith [Real.add_one_le_exp (-t)]

theorem kickSq {t : ℝ} (a : 0 ≤ t) : kickX t^2 ≤ 2*t := by
  nlinarith [decayCircle t,decayShort a,sq_nonneg (1-decayX t)]

theorem kickPos {t : ℝ} (a : 0 < t) : 0 < kickX t := by
  have h : decayX t < 1 := by rw [decayX,max_eq_left a.le]; exact Real.exp_lt_one_iff.mpr (by linarith)
  exact Real.sqrt_pos.mpr (by nlinarith [(decayRange t).1])

def shiftSize (t : ℝ) := (1-decayX t)/kickX t
theorem shiftSizeBound {t : ℝ} (a : 0 < t) : shiftSize t ^2 ≤ t := by
  apply le_trans _ (decayShort a.le)
  rw [shiftSize,div_pow,div_le_iff₀ (sq_pos_of_pos (kickPos a))]
  have h := decayRange t
  exact pow_two (1-decayX t) ▸ mul_le_mul_of_nonneg_left (by nlinarith [h.1,h.2,decayCircle t] :
    1-decayX t ≤ kickX t^2) (sub_nonneg.mpr h.2)

end Marked
end
end

/-! EulerOU -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable (D : MeshData n)
def moveX (t : ℝ) (s x z : Field n) := ouPt s (decayX t) (kickX t) x z

theorem moveExpand (t : ℝ) (s x z : Field n) :
    moveX t s x z = (decayX t • x + (1-decayX t) • s) + kickX t • z := by
  ext i
  simp [moveX,ouPt,smul_eq_mul]
  ring

theorem moveShift {t : ℝ} (a : 0 < t) (s u x z : Field n) :
    moveX t s x (z + shiftSize t • (u-s)) = moveX t u x z := by
  have h : kickX t * shiftSize t = 1-decayX t := by rw [shiftSize,mul_div_cancel₀ _ (kickPos a).ne']
  rw [moveExpand,moveExpand,smul_add,smul_smul,h,smul_sub]
  abel

def nextX (t : ℝ) (x z : Field n) := moveX t (centerX D x) x z

theorem nextMeas {E : Type} [MeasurableSpace E] {t : E → ℝ} {x z : E → Field n}
    (a : Measurable t) (b : Measurable x) (c : Measurable z) :
    Measurable (fun e => nextX D (t e) (x e) (z e)) := by
  have h := (centerMeas D).comp b
  simp only [Function.comp_def] at h
  unfold nextX moveX ouPt decayX kickX
  unfold decayX
  fun_prop

theorem nextInt (t : ℝ) (x : Field n) (v : tests (Field n)) :
    Integrable (fun z => v.val (nextX D t x z)) (gaussian n) :=
  ouInt _ _ _ _ v

def evolveX (t : ℝ) : Module.End ℝ (tests (Field n)) where
  toFun v := ⟨fun x => ∫ z, v.val (nextX D t x z) ∂gaussian n, by
    have := gaussian_prob n
    obtain ⟨m,C,b⟩ := v.property
    exact ⟨whiteMeas (m.comp (nextMeas D measurable_const measurable_fst measurable_snd)),
      C,fun x => boundAvg fun _ => b _⟩⟩
  map_add' v w := by
    apply Subtype.ext
    funext u
    exact integral_add (nextInt D t u v) (nextInt D t u w)
  map_smul' a v := by
    apply Subtype.ext
    funext u
    exact integral_const_mul a (fun z => v.val (nextX D t u z))

theorem evolveVal (t : ℝ) (v : tests (Field n)) (x : Field n) :
    (evolveX D t v).val x = ∫ z, v.val (nextX D t x z) ∂gaussian n := rfl

theorem evolveBound (t : ℝ) {v : tests (Field n)} {C : ℝ} (b : ∀ x, |v.val x| ≤ C)
    (u : Field n) : |(evolveX D t v).val u| ≤ C := by
  have := gaussian_prob n
  rw [evolveVal]
  exact boundAvg fun _ => b _

theorem nextSquare {t : ℝ} (a : 0 ≤ t) (x : Field n) :
    Integrable (fun z => sqX (nextX D t x z)) (gaussian n) ∧
    (∫ z, sqX (nextX D t x z) ∂gaussian n) ≤ sqX x + t * capX D := by
  have d := decayRange t
  have b := centerCap D x
  unfold nextX
  simp_rw [moveExpand]
  refine ⟨(squareAffine _ _).1,?_⟩
  rw [(squareAffine _ _).2]
  have e := sqConvex ⟨d.1.le,d.2⟩ x (centerX D x)
  nlinarith [mul_le_mul_of_nonneg_right (decayShort a) (sqNN (centerX D x)),
    mul_le_mul_of_nonneg_right (kickSq a) (whiteNN n), mul_le_mul_of_nonneg_left b a,
    mul_nonneg (sub_nonneg.mpr d.2) (sqNN x)]

def lifeX (x : Field n) := sqX x + capX D

theorem nextJump {t : ℝ} (a : 0 ≤ t) (x : Field n) :
    Integrable (fun z => sqX (x-nextX D t x z)) (gaussian n) ∧
    (∫ z, sqX (x-nextX D t x z) ∂gaussian n) ≤ 2*t * lifeX D x := by
  have u (z : Field n) : x-nextX D t x z =
      (1-decayX t) • (x-centerX D x) + (-kickX t) • z := by
    unfold nextX
    rw [moveExpand]
    ext i
    simp [smul_eq_mul]
    ring
  simp_rw [u]
  refine ⟨(squareAffine _ _).1,?_⟩
  rw [(squareAffine _ _).2,neg_sq,show ∀ (c : ℝ) (v : Field n), sqX (c • v) = c^2 * sqX v from
    fun c v => by simp [sqX,smul_dotProduct,dotProduct_smul,sq,mul_assoc]]
  have l := decayRange t
  have h : (1-decayX t)^2 ≤ t := by nlinarith [decayShort a,l.1,l.2]
  unfold lifeX
  nlinarith only [mul_le_mul_of_nonneg_right h (sqNN (x-centerX D x)),
    mul_le_mul_of_nonneg_right (kickSq a) (whiteNN n),
    mul_le_mul_of_nonneg_left (subSqLe x (centerX D x)) a,
    mul_le_mul_of_nonneg_left (centerCap D x) a, mul_nonneg a (whiteNN n)]

end Marked
end
end

/-! OneStep -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable (D : MeshData n)
def liftedX (v : tests (Field n)) : tests (Field n) :=
  ⟨fun x => upX (v.val x),by
    obtain ⟨m,C,b⟩ := v.property
    refine ⟨(m.add (m.pow_const 2)),C+C^2,fun x => ?_⟩
    unfold upX
    exact (abs_add_le _ _).trans (add_le_add (b _) (by rw [abs_pow]
                                                       exact pow_le_pow_left₀ (abs_nonneg _) (b x) _))⟩

theorem refreshCost {t : ℝ} (a : 0 < t) (l : 4 * capX D * t ≤ 1)
    {v : tests (Field n)} (b : ∀ z, |v.val z| ≤ 1) (x : Field n) :
    upX ((refreshed D t v).val x) ≤ (evolveX D t (liftedX v)).val x + 3*(4 * capX D * t)^2 := by
  let s := fun i => shiftSize t • (atomX D i - centerX D x)
  have q (i : Fin (n+1)) : ∑ j, draw D x j * s j i = 0 := by
    simp only [s,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,
      mul_left_comm (draw D x _) (shiftSize t),← Finset.mul_sum,mul_sub,sum_sub_distrib,
      ← Finset.sum_mul,← centerAvg,draw_sum,one_mul,sub_self]
  have k (i j : Spins n) : |∑ a, s i a*s j a| ≤ 4*capX D*t := by
    change |s i ⬝ᵥ s j| ≤ _
    unfold s
    rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq,abs_mul,
      abs_of_nonneg (sq_nonneg _),mul_comm _ t]
    exact mul_le_mul (shiftSizeBound a) (atomDelta D x _ _) (abs_nonneg _) a.le
  let f := fun z => v.val (nextX D t x z)
  have m : Measurable f := v.property.1.comp
    (nextMeas D measurable_const measurable_const measurable_id)
  have e := centeredPenalty (draw_sum D x) (fun i => (draw_pos D _ i).le) q l k m (fun _ => b _)
  have e' (i : Spins n) (z : Field n) : f (z + s i) = v.val (moveX t (atomX D i) x z) := by
    unfold f nextX s
    rw [moveShift a]
  simp_rw [e'] at e
  exact e

theorem frozenStep {t : ℝ} (a : 0 < t) (H : FineX D) {k : ℝ} (u : |k| ≤ 1)
    {v : tests (Field n)} (b : ∀ z, |v.val z| ≤ 1) (x y : Field n) :
    (1+2*k) * ((∫ z, v.val (moveX t (centerX D x) y z) ∂gaussian n) - k) ≤
    (evolveX D t (liftedX v)).val y - upX k + 6*t * sqX (x-y) := by
  let s := shiftSize t • (centerX D x - centerX D y)
  have m : Measurable (fun z => v.val (nextX D t y z)) := v.property.1.comp
    (nextMeas D measurable_const measurable_const measurable_id)
  have h := singlePenalty u m (fun _ => b _) s
  have e (z : Field n) : nextX D t y (z+s) = moveX t (centerX D x) y z :=
    moveShift a _ _ _ _
  simp_rw [e,← sqExpand] at h
  refine h.trans (add_le_add le_rfl ?_)
  have j : sqX s = shiftSize t ^2 * sqX (centerX D x - centerX D y) := by
    simp only [s,sqX,smul_dotProduct,dotProduct_smul,smul_eq_mul,sq,mul_assoc]
  rw [j,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (shiftSizeBound a) (centerShort D H x y) (sqNN _) a.le) (by norm_num)

end Marked
end
end

/-! ComposeOU -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

theorem circleTwo {t : ℝ} (a : 0 < t) :
    decayX (t+t) = decayX t ^ 2 ∧
    (decayX t * kickX t / kickX (t+t))^2 + (kickX t / kickX (t+t))^2 = 1 := by
  have e : decayX (t+t) = decayX t ^ 2 := by
    unfold decayX
    rw [max_eq_left (add_nonneg a.le a.le),max_eq_left a.le,neg_add,Real.exp_add,sq]
  refine ⟨e,?_⟩
  rw [div_pow,div_pow,← add_div,div_eq_iff (sq_pos_of_pos (kickPos (add_pos a a))).ne']
  have b := decayCircle (t+t)
  rw [e] at b
  linear_combination (decayX t^2+1)*(decayCircle t) - b

theorem moveTwo {t : ℝ} (a : 0 < t) (s x : Field n) (z : Pair n) :
    moveX t s (moveX t s x z.1) z.2 =
    moveX (t+t) s x (reflectPair (decayX t*kickX t/kickX (t+t)) (kickX t/kickX (t+t)) z).1 := by
  have p := (kickPos (add_pos a a)).ne'
  ext i
  simp only [moveX,ouPt,reflectPair,LinearMap.coe_mk,AddHom.coe_mk,
    Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,(circleTwo a).1]
  rw [mul_add (kickX (t+t)),← mul_assoc (kickX (t+t)),← mul_assoc (kickX (t+t)),
    mul_div_cancel₀ _ p,mul_div_cancel₀ _ p]
  ring

theorem sameAtom {t : ℝ} (a : 0 < t) (s x : Field n) (v : tests (Field n)) :
    (∫ y, ∫ z, v.val (moveX t s (moveX t s x y) z) ∂gaussian n ∂gaussian n) =
    ∫ z, v.val (moveX (t+t) s x z) ∂gaussian n := by
  have := pair_prob n
  let f := fun z : Pair n => v.val (moveX t s (moveX t s x z.1) z.2)
  let g := fun z : Pair n => v.val (moveX (t+t) s x z.1)
  obtain ⟨l,C,b⟩ := v.property
  have m : Measurable f := l.comp
    (ouM _ measurable_const measurable_const
      (ouM _ measurable_const measurable_const measurable_const measurable_fst) measurable_snd)
  have p : Measurable g := l.comp
    (ouM _ measurable_const measurable_const measurable_const measurable_fst)
  have h : Integrable f (pairLaw n) := boundInt m (fun _ => b _)
  refine (twoWhite h).trans ?_
  have j := reflect_eval (circleTwo a).2 p
  have e : f = fun z => g (reflectPair (decayX t*kickX t/kickX (t+t))
      (kickX t/kickX (t+t)) z) := funext fun z => congrArg v.val (moveTwo a s x z)
  rw [e,j,gaussian_eval]
  exact first_white (fun z => v.val (moveX (t+t) s x z))

end Marked
end
end

/-! SplitCost -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable (D : MeshData n)
theorem penaltyAverage {f g w : Field n → ℝ} {k a : ℝ}
    (i : Integrable f (gaussian n)) (j : Integrable g (gaussian n)) (l : Integrable w (gaussian n))
    (e : (∫ z, f z ∂gaussian n) = k)
    (h : ∀ z, (1+2*k) * (f z-k) ≤ g z - upX k + a * w z) :
    upX k ≤ (∫ z, g z ∂gaussian n) + a * ∫ z, w z ∂gaussian n := by
  have := gaussian_prob n
  have b := i.sub' (integrable_const k)
  have c := j.sub' (integrable_const (upX k))
  have z := integral_mono (b.const_mul (1+2*k)) (c.fun_add (l.const_mul a)) h
  rw [integral_const_mul,integral_sub i (integrable_const _),e,
    integral_add c (l.const_mul _),integral_sub j (integrable_const _),integral_const_mul] at z
  simp only [integral_const,probReal_univ,one_smul,sub_self,mul_zero] at z
  linarith

theorem splitCost {t : ℝ} (a : 0 < t) (H : FineX D)
    {v : tests (Field n)} (b : ∀ z, |v.val z| ≤ 1) (x : Field n) :
    upX ((evolveX D (t+t) v).val x) ≤ ((evolveX D t ^ 2) (liftedX v)).val x +
      12*t^2 * lifeX D x := by
  have := gaussian_prob n
  let f := fun y => ∫ z, v.val (moveX t (centerX D x) (nextX D t x y) z) ∂gaussian n
  have m : Measurable f := whiteMeas (v.property.1.comp
    (ouM _ measurable_const measurable_const (nextMeas D measurable_const measurable_const
      measurable_fst) measurable_snd))
  have i : Integrable f (gaussian n) := boundInt m (fun _ => boundAvg fun _ => b _)
  have k := penaltyAverage i (nextInt D t x (evolveX D t (liftedX v))) (nextJump D a.le x).1
    (k:=(evolveX D (t+t) v).val x) (a:=6*t) (sameAtom a (centerX D x) x v)
    (fun z => frozenStep D a H (evolveBound D _ b x) b x (nextX D t x z))
  refine k.trans (add_le_add ?_ ?_)
  · rw [sq,Module.End.mul_apply]
    exact le_rfl
  · exact (mul_le_mul_of_nonneg_left (nextJump D a.le x).2 (by positivity : 0 ≤ 6*t)).trans
      (le_of_eq (by ring))

end Marked
end
end


#check Marked.whiteExpInt
#print axioms Marked.whiteExpInt
#check Marked.whiteSquareInt
#print axioms Marked.whiteSquareInt
#check Marked.oddWhite
#print axioms Marked.oddWhite
#check Marked.whiteNN
#print axioms Marked.whiteNN
#check Marked.squareAffine
#print axioms Marked.squareAffine
#check Marked.capOne
#print axioms Marked.capOne
#check Marked.capPos
#print axioms Marked.capPos
#check Marked.atomCap
#print axioms Marked.atomCap
#check Marked.centerCap
#print axioms Marked.centerCap
#check Marked.subSqLe
#print axioms Marked.subSqLe
#check Marked.atomDelta
#print axioms Marked.atomDelta
#check Marked.decayShort
#print axioms Marked.decayShort
#check Marked.kickSq
#print axioms Marked.kickSq
#check Marked.kickPos
#print axioms Marked.kickPos
#check Marked.shiftSizeBound
#print axioms Marked.shiftSizeBound
#check Marked.moveExpand
#print axioms Marked.moveExpand
#check Marked.moveShift
#print axioms Marked.moveShift
#check Marked.nextMeas
#print axioms Marked.nextMeas
#check Marked.nextInt
#print axioms Marked.nextInt
#check Marked.evolveVal
#print axioms Marked.evolveVal
#check Marked.evolveBound
#print axioms Marked.evolveBound
#check Marked.nextSquare
#print axioms Marked.nextSquare
#check Marked.nextJump
#print axioms Marked.nextJump
#check Marked.refreshCost
#print axioms Marked.refreshCost
#check Marked.frozenStep
#print axioms Marked.frozenStep
#check Marked.circleTwo
#print axioms Marked.circleTwo
#check Marked.moveTwo
#print axioms Marked.moveTwo
#check Marked.sameAtom
#print axioms Marked.sameAtom
#check Marked.penaltyAverage
#print axioms Marked.penaltyAverage
#check Marked.splitCost
#print axioms Marked.splitCost
