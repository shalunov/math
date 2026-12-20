module
public import PosteriorIdentify


/-! NoiseStep -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable (D : MeshData n)
def tickPt (t r : ℝ) (x z : Field n) := meanMove D t x + r • z
def actualAmp (t : ℝ) := Real.sqrt (2*dropX t)

theorem tickM (t r : ℝ) : Measurable (fun p : Field n × Field n => tickPt D t r p.1 p.2) := by
  have h := centerMeas D
  unfold tickPt meanMove
  fun_prop

theorem tickInt (t r : ℝ) (x : Field n) (v : TestX n) :
    Integrable (fun z => v.val (tickPt D t r x z)) (gaussian n) := by
  have := gaussian_prob n
  obtain ⟨C,_,b⟩ := testCapX v
  have m : Measurable (fun z => tickPt D t r x z) := by unfold tickPt; fun_prop
  exact boundInt (v.property.1.comp m) (C:=C) fun _ => b _

def tickOp (t r : ℝ) : MoveOp n where
  toFun v := ⟨fun x => ∫ z, v.val (tickPt D t r x z) ∂gaussian n, by
    have := gaussian_prob n
    obtain ⟨m,C,b⟩ := v.property
    exact ⟨whiteMeas (m.comp (tickM D t r)), C,fun x => boundAvg fun _ => b _⟩⟩
  map_add' v w := by
    apply Subtype.ext
    funext u
    exact integral_add (tickInt D t r u v) (tickInt D t r u w)
  map_smul' a v := by
    apply Subtype.ext
    funext u
    exact integral_const_mul a (fun z => v.val (tickPt D t r u z))

def rawX (t : ℝ) := tickOp D t (actualAmp t)
theorem tickKeeps (t r : ℝ) : KeepsX (tickOp D t r) := by
  have := gaussian_prob n
  intro v C b x
  exact boundAvg (μ:=gaussian n) (f:=fun z => v.val (tickPt D t r x z)) fun _ => b _

theorem tickVal (t r : ℝ) (v : TestX n) (x : Field n) :
    (tickOp D t r v).val x = ∫ z, v.val (tickPt D t r x z) ∂gaussian n := rfl

theorem matchedTick (t : ℝ) : tickOp D t (kickX t) = evolveX D t := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  funext x
  simp only [tickVal,evolveVal,nextX,moveExpand,tickPt,meanMove]

def magX (x : Field n) := Real.sqrt (sqX x)
def LipsX (v : TestX n) (L : ℝ) :=
  ∀ x y, |v.val x - v.val y| ≤ L * magX (x-y)

theorem magNN (x : Field n) : 0 ≤ magX x := Real.sqrt_nonneg _
theorem magSM (c : ℝ) (x : Field n) : magX (c • x) = |c| * magX x := by
  have a : sqX (c • x) = c^2 * sqX x := by
    simp only [sqX,smul_dotProduct,dotProduct_smul,smul_eq_mul,sq,mul_assoc]
  rw [magX,a,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]
  rfl

theorem contractTick (H : FineX D) {t : ℝ} (p : 0 < t) (r : ℝ) (x y z : Field n) :
    magX (tickPt D t r x z - tickPt D t r y z) ≤ Real.sqrt (dampX D t)*magX (x-y) := by
  have l := decayRange t
  have a : tickPt D t r x z - tickPt D t r y z =
      decayX t • (x-y) + (1-decayX t) • (centerX D x-centerX D y) := by
    simp only [tickPt,meanMove,smul_sub]
    abel
  rw [a,magX,magX,← Real.sqrt_mul (dampRange D H p).1]
  apply Real.sqrt_le_sqrt
  refine (sqConvex ⟨l.1.le,l.2⟩ _ _).trans ?_
  rw [dampX,dropX,add_mul,mul_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (centerContract D H x y) (dropNN t))

end Marked
end
end

/-! CompareStep -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable (D : MeshData n)
theorem tickLip (H : FineX D) {t : ℝ} (p : 0 < t) (r : ℝ) {v : TestX n}
    {L : ℝ} (a : 0 ≤ L) (b : LipsX v L) :
    LipsX (tickOp D t r v) (Real.sqrt (dampX D t)*L) := by
  have := gaussian_prob n
  intro x y
  rw [tickVal,tickVal,← integral_sub (tickInt D t r x v) (tickInt D t r y v)]
  apply boundAvg
  intro z
  rw [mul_comm (Real.sqrt _),mul_assoc]
  exact (b _ _).trans (mul_le_mul_of_nonneg_left (contractTick D H p r x y z) a)

theorem tickLipPower (H : FineX D) {t : ℝ} (p : 0 < t) (r : ℝ) {v : TestX n}
    {L : ℝ} (a : 0 ≤ L) (b : LipsX v L) (k : ℕ) :
    LipsX ((tickOp D t r ^ k) v) (Real.sqrt (dampX D t)^k * L) := by
  induction k with
  | zero => simpa using b
  | succ k ih =>
    rw [pow_succ',Module.End.mul_apply,pow_succ',mul_assoc]
    exact tickLip D H p r (by positivity) ih

theorem magLin (x : Field n) : magX x ≤ 1 + sqX x := by
  have p : magX x ^2 = sqX x := Real.sq_sqrt (sqNN x)
  nlinarith [sq_nonneg (magX x - 1)]

theorem tickDiff (t r s : ℝ) {v : TestX n} {L : ℝ} (a : 0 ≤ L)
    (b : LipsX v L) (x : Field n) :
    |(tickOp D t r v).val x - (tickOp D t s v).val x| ≤
      L * |r-s| * (1 + whiteMoment n) := by
  have := gaussian_prob n
  have u := (integrable_const (μ:=gaussian n) (1:ℝ)).fun_add (whiteSquareInt n)
  rw [tickVal,tickVal,← integral_sub (tickInt D t r x v) (tickInt D t s x v),
    ← Real.norm_eq_abs]
  have w := norm_integral_le_of_norm_le ((u.const_mul (L * |r-s|)))
    (f:=fun z => v.val (tickPt D t r x z) - v.val (tickPt D t s x z))
    (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]
      apply (b _ _).trans
      rw [tickPt,tickPt,add_sub_add_left_eq_sub,← sub_smul,magSM,← mul_assoc]
      exact mul_le_mul_of_nonneg_left (magLin z) (by positivity))
  rw [integral_const_mul,integral_add (integrable_const _) (whiteSquareInt n),
    integral_const,probReal_univ,one_smul] at w
  exact w

theorem ampEstimate (t : ℝ) : |actualAmp t - kickX t| ≤ dropX t * actualAmp t := by
  have k : 0 ≤ kickX t := Real.sqrt_nonneg _
  have l : 0 ≤ actualAmp t := Real.sqrt_nonneg _
  have m : actualAmp t ^2 = 2 * dropX t := Real.sq_sqrt (mul_nonneg (by norm_num) (dropNN _))
  have p : kickX t^2 = actualAmp t ^2 - dropX t ^2 := by
    rw [m,dropX]
    linarith [decayCircle t]
  have d : dropX t ≤ 1 := sub_le_self _ (decayRange t).1.le
  have e : 0 ≤ actualAmp t - dropX t * actualAmp t :=
    sub_nonneg.mpr (mul_le_of_le_one_left l d)
  have y : (actualAmp t - dropX t * actualAmp t)^2 ≤ kickX t^2 := by
    rw [p,← one_sub_mul, mul_pow,m]
    nlinarith [mul_le_of_le_one_right (sq_nonneg (dropX t)) d]
  rw [abs_of_nonneg (by nlinarith [sq_nonneg (dropX t)] : 0 ≤ actualAmp t - kickX t)]
  nlinarith

end Marked
end
end

/-! RawLimit -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable (D : MeshData n)
def scaleX (t : ℝ) := 2 * actualAmp t * (1 + whiteMoment n) / (1-thetaX D)

theorem scaleNN (H : FineX D) (t : ℝ) : 0 ≤ scaleX D t :=
  div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    (add_nonneg zero_le_one (whiteNN _))) (sub_nonneg.mpr H.fine.le)

theorem scaleAbsorb (H : FineX D) {t : ℝ} (p : 0 < t) :
    |actualAmp t - kickX t| * (1 + whiteMoment n) +
      Real.sqrt (dampX D t)*scaleX D t ≤ scaleX D t := by
  have d := Real.sq_sqrt (dampRange D H p).1
  have k : 2*Real.sqrt (dampX D t) ≤ 1+dampX D t := by
    nlinarith [sq_nonneg (Real.sqrt (dampX D t)-1)]
  have z : 1 - dampX D t = dropX t * (1-thetaX D) := by unfold dampX dropX; ring
  have r : (1-thetaX D) * scaleX D t = 2 * actualAmp t * (1 + whiteMoment n) :=
    mul_div_cancel₀ _ (sub_pos.mpr H.fine).ne'
  have y := mul_le_mul_of_nonneg_right k (scaleNN D H t)
  have w := congrArg (fun c => c*scaleX D t) z
  have s := congrArg (fun c => dropX t*c) r
  linarith only [y,w,s,mul_le_mul_of_nonneg_right (ampEstimate t)
    (add_nonneg zero_le_one (whiteNN n))]

theorem rawCompare (H : FineX D) {t : ℝ} (p : 0 < t) (k : ℕ) {v : TestX n}
    {L : ℝ} (a : 0 ≤ L) (b : LipsX v L) (x : Field n) :
    |((rawX D t ^ k) v).val x - ((evolveX D t ^ k) v).val x| ≤ L * scaleX D t := by
  induction k generalizing v L with
  | zero => simp [mul_nonneg a (scaleNN D H t)]
  | succ k ih =>
    rw [pow_succ,pow_succ,Module.End.mul_apply,Module.End.mul_apply]
    have z := ih (mul_nonneg (Real.sqrt_nonneg _) a) (tickLip D H p (actualAmp t) a b)
    have q : ∀ y, |(rawX D t v - evolveX D t v : TestX n).val y| ≤
        L * |actualAmp t-kickX t| * (1+whiteMoment n) := by
      rw [← matchedTick]
      exact tickDiff D t (actualAmp t) _ a b
    have r := powerBound D t k q x
    rw [map_sub] at r
    refine (abs_sub_le _ _ _).trans ((add_le_add z r).trans ?_)
    linarith only [mul_le_mul_of_nonneg_left (scaleAbsorb D H p) a]

theorem scaleZero {d : ℕ → ℝ} (l : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun m => scaleX D (d m)) atTop (𝓝 0) := by
  have a : Continuous (scaleX D) := by unfold scaleX actualAmp dropX decayX; fun_prop
  have e : scaleX D 0 = 0 := by simp [scaleX,actualAmp,dropX,decayX]
  simpa only [e,Function.comp_def] using (a.tendsto 0).comp l

theorem closeSeqX {u v : ℕ → ℝ} {x : ℝ} (vlim : Tendsto v atTop (𝓝 x))
    {c : ℕ → ℝ} (h : ∀ m, |u m - v m| ≤ c m) (p : Tendsto c atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 x) := by
  have g : Tendsto (fun m => u m-v m) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun m => by
      rw [sub_zero,Real.norm_eq_abs]; exact h m) p
  simpa only [sub_add_cancel,zero_add] using g.add vlim

end Marked
end
end

/-! Burn -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

def longN (m : ℕ) := ((m:ℝ)+1)
def shortX (m : ℕ) := (longN m)⁻¹
def fineTick (m : ℕ) := shortX m^4
def burnX (m : ℕ) := (m+1)^5
theorem longTop : Tendsto longN atTop atTop := tendsto_atTop_mono (f:=fun n : ℕ => (n:ℝ))
  (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
theorem longPos (m : ℕ) : 0 < longN m := by unfold longN; positivity
theorem shortPos (m : ℕ) : 0 < shortX m := inv_pos.mpr (longPos _)
theorem shortLe (m : ℕ) : shortX m ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_left (by positivity))
theorem shortLimit : Tendsto shortX atTop (𝓝 0) := longTop.inv_tendsto_atTop
theorem fineTickPos (m : ℕ) : 0 < fineTick m := pow_pos (shortPos m) _
theorem fineTickLe (m : ℕ) : fineTick m ≤ 1 := pow_le_one₀ (shortPos _).le (shortLe _)
theorem fineTickLimit : Tendsto fineTick atTop (𝓝 0) := by
  have r := shortLimit.pow 4
  rw [zero_pow (by decide : 4 ≠ 0)] at r
  exact r
theorem burnTime (m : ℕ) : burnX m * fineTick m = longN m := by
  have e : (burnX m : ℝ) = longN m ^5 := by simp [burnX,longN]
  have p := longPos m
  rw [e,fineTick,shortX]
  field_simp

theorem dropHalf {t : ℝ} (a : 0 < t) (b : t ≤ 1) : t/2 ≤ dropX t := by
  have p := Real.add_one_le_exp t
  have e : decayX t * Real.exp t = 1 := by
    rw [decayX,max_eq_left a.le,← Real.exp_add,neg_add_cancel,Real.exp_zero]
  unfold dropX
  apply le_of_mul_le_mul_right _ (Real.exp_pos t)
  nlinarith [mul_nonneg (sub_nonneg.mpr b) a.le]

variable (D : MeshData n)
theorem dampKill (H : FineX D) :
    Tendsto (fun m => Real.sqrt (dampX D (fineTick m)) ^ burnX m) atTop (𝓝 0) := by
  have e : 0 < 1-thetaX D := sub_pos.mpr H.fine
  have l := Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (longTop.atTop_mul_const (show 0 < (1-thetaX D)/4 by positivity)))
  apply squeeze_zero (fun _ => pow_nonneg (Real.sqrt_nonneg _) _) _ l
  intro m
  let t := fineTick m
  have p : 0 < t := fineTickPos _
  have q := Real.sq_sqrt (dampRange D H p).1
  have y : 1 - dampX D t = dropX t * (1-thetaX D) := by unfold dampX dropX; ring
  have r : Real.sqrt (dampX D t) ≤ Real.exp (-(t*((1-thetaX D)/4))) := by
    apply le_trans _ (Real.add_one_le_exp _)
    nlinarith [mul_le_mul_of_nonneg_right (dropHalf p (fineTickLe m)) e.le,
      sq_nonneg (Real.sqrt (dampX D t)-1)]
  refine (pow_le_pow_left₀ (Real.sqrt_nonneg _) r (burnX m)).trans_eq ?_
  rw [← Real.exp_nat_mul,mul_neg,← mul_assoc,show burnX m * t = longN m from burnTime m]
  rfl

end Marked
end
end

/-! Relaxation -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer 
open scoped ENNReal
namespace Marked
open Finset Matrix
variable {n : ℕ}

variable (D : MeshData n)
def burnP (m : ℕ) := refreshed D (fineTick m) ^ burnX m
def burnQ (m : ℕ) := evolveX D (fineTick m) ^ burnX m
def burnRaw (m : ℕ) := rawX D (fineTick m) ^ burnX m

theorem burnStation (m : ℕ) (v : TestX n) :
    (∫ x, (burnP D m v).val x ∂lawX D) = ∫ x, v.val x ∂lawX D := by
  have := lawX_prob D
  exact symmetricMean (symmetricPow (refreshBalance D (decayCircle (fineTick m))) (burnX m))
    (unitPow (refreshUnit D _ _) _) v

theorem burnBound (m : ℕ) (v : TestX n) : ∀ C : ℝ, (∀ x, |v.val x| ≤ C) →
    ∀ x, |(burnP D m v).val x| ≤ C := by
  intro C h x
  have w := action_bound (refreshFamily D (burnX m)) v h (burnX m * fineTick m) x
  change |((refreshed D ((burnX m * fineTick m)/(burnX m:ℝ)) ^ burnX m) v).val x| ≤ C at w
  rw [mul_div_cancel_left₀ _ (by unfold burnX; positivity : (burnX m:ℝ) ≠ 0)] at w
  exact w

theorem preError (m : ℕ) (l : 4 * capX D * fineTick m ≤ 1) {v : TestX n} {C : ℝ}
    (c : 0 < C) (h : ∀ x, |v.val x| ≤ C) (x : Field n) :
    |(burnP D m v).val x - (burnQ D m v).val x| ≤
    C * (1 + 48 * capX D ^2 * (lifeX D x + capX D)) * shortX m := by
  let r := fineTick m
  have p : 0 < r := fineTickPos m
  have e : StaysX (refreshed D r) := fun _ g => refreshBound D _ _ g
  have g : ChargeX D (refreshed D r) r 1 (3*(4*capX D*r)^2) := by
    intro w q y
    rw [pow_one]
    exact (refreshCost D p l q y).trans (add_le_add le_rfl
      (le_mul_of_one_le_right (by positivity) (oneLife D y)))
  have u : (burnX m : ℝ) = longN m ^ 5 := by simp [burnX,longN]
  have q := longPos m
  have b : 3*(4*capX D*r)^2*burnX m ≤ shortX m ^2 * (48*capX D^2*shortX m) := by
    rw [u]
    unfold r fineTick shortX
    exact le_of_eq (by field_simp; ring)
  have z := compareAll D (shortPos m) (shortLe m) p.le (by positivity) e g b c h x
  rw [one_mul,Nat.cast_one,one_mul,burnTime] at z
  refine z.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl ?_) c.le) (shortPos _).le)
  have t : shortX m*longN m = 1 := inv_mul_cancel₀ q.ne'
  linarith only [mul_le_mul_of_nonneg_left (mul_le_of_le_one_left
    (lifePos D x).le (shortLe m)) (sq_nonneg (capX D)),
    congrArg (fun y => capX D^3 * y) t]

theorem rawMix (H : FineX D) {u : ℕ → TestX n} {v : TestX n} (g : MovingX u v)
    {L : ℝ} (a : 0 ≤ L) (b : ∀ m, LipsX (u m) L) :
    Tendsto (fun m => (burnRaw D m (u m)).val 0) atTop (𝓝 (∫ x, v.val x ∂lawX D)) := by
  have := lawX_prob D
  obtain ⟨C,k⟩ := g.bdd
  have y : Tendsto (fun m => ∫ x, (burnP D m (u m)).val x ∂lawX D) atTop
      (𝓝 (∫ x, v.val x ∂lawX D)) := by
    simp_rw [burnStation]
    exact tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun m => (u m).property.1.aestronglyMeasurable) (integrable_const _)
      (fun m => ae_of_all _ fun _ => (Real.norm_eq_abs _).le.trans (k m _))
      (ae_of_all _ fun x => g.lim tendsto_id (tendsto_const_nhds (x:=x)))
  let F := fun m x => (burnP D m (u m)).val x - (burnQ D m (u m)).val 0
  have j (x : Field n) : Tendsto (fun m => F m x) atTop (𝓝 0) := by
    have r := (dampKill D H).mul_const L |>.mul_const (magX (x-0))
    have c := shortLimit.const_mul
      (max 1 C * (1 + 48 * capX D ^2 * (lifeX D x + capX D)))
    have t := (fineTickLimit.const_mul (4*capX D))
    rw [mul_zero] at t
    have z := c.add r
    rw [mul_zero,zero_mul,zero_mul,zero_add] at z
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ z
    filter_upwards [t.eventually (gt_mem_nhds zero_lt_one)] with m l
    have w := tickLipPower D H (fineTickPos m) (kickX (fineTick m)) a (b m) (burnX m) x 0
    rw [matchedTick] at w
    rw [sub_zero,Real.norm_eq_abs]
    exact (abs_sub_le _ _ _).trans (add_le_add (preError D m (le_of_lt l)
      (zero_lt_one.trans_le (le_max_left 1 C)) (fun y => (k m y).trans (le_max_right _ _)) x) w)
  have z := tendsto_integral_of_dominated_convergence (μ:=lawX D) (F:=F)
    (f:=fun _ => (0:ℝ)) (fun _ => C+C)
    (fun m => ((burnP D m (u m)).property.1.sub measurable_const).aestronglyMeasurable)
    (integrable_const _) (fun m => ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]
      exact (abs_sub _ _).trans (add_le_add (burnBound D m _ _ (k m) x)
        (powerBound D _ _ (k m) 0))) (ae_of_all _ j)
  simp only [F,integral_sub (Marked.test_int (lawX D) _) (integrable_const _),
    integral_const,probReal_univ,one_smul] at z
  have t := y.sub z
  simp only [sub_sub_cancel,sub_zero] at t
  have r := (scaleZero D fineTickLimit).const_mul L
  rw [mul_zero] at r
  exact closeSeqX t (fun m => rawCompare D H (fineTickPos m) (burnX m) a (b m) 0) r

end Marked
end
end


#check Marked.tickM
#print axioms Marked.tickM
#check Marked.tickInt
#print axioms Marked.tickInt
#check Marked.tickKeeps
#print axioms Marked.tickKeeps
#check Marked.tickVal
#print axioms Marked.tickVal
#check Marked.matchedTick
#print axioms Marked.matchedTick
#check Marked.magNN
#print axioms Marked.magNN
#check Marked.magSM
#print axioms Marked.magSM
#check Marked.contractTick
#print axioms Marked.contractTick
#check Marked.tickLip
#print axioms Marked.tickLip
#check Marked.tickLipPower
#print axioms Marked.tickLipPower
#check Marked.magLin
#print axioms Marked.magLin
#check Marked.tickDiff
#print axioms Marked.tickDiff
#check Marked.ampEstimate
#print axioms Marked.ampEstimate
#check Marked.scaleNN
#print axioms Marked.scaleNN
#check Marked.scaleAbsorb
#print axioms Marked.scaleAbsorb
#check Marked.rawCompare
#print axioms Marked.rawCompare
#check Marked.scaleZero
#print axioms Marked.scaleZero
#check Marked.closeSeqX
#print axioms Marked.closeSeqX
#check Marked.longTop
#print axioms Marked.longTop
#check Marked.longPos
#print axioms Marked.longPos
#check Marked.shortPos
#print axioms Marked.shortPos
#check Marked.shortLe
#print axioms Marked.shortLe
#check Marked.shortLimit
#print axioms Marked.shortLimit
#check Marked.fineTickPos
#print axioms Marked.fineTickPos
#check Marked.fineTickLe
#print axioms Marked.fineTickLe
#check Marked.fineTickLimit
#print axioms Marked.fineTickLimit
#check Marked.burnTime
#print axioms Marked.burnTime
#check Marked.dropHalf
#print axioms Marked.dropHalf
#check Marked.dampKill
#print axioms Marked.dampKill
#check Marked.burnStation
#print axioms Marked.burnStation
#check Marked.burnBound
#print axioms Marked.burnBound
#check Marked.preError
#print axioms Marked.preError
#check Marked.rawMix
#print axioms Marked.rawMix
