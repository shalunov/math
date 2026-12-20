module
public import SKTilt

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator
namespace SK

variable {n : ℕ}
def shiftJ (J : Bonds n) (e : Pair n) (t : ℝ) : Bonds n :=
  fun f => J f + if f = e then t else 0

theorem shift_zero (J : Bonds n) (e : Pair n) : shiftJ J e 0 = J := by ext; simp [shiftJ]

def edgeD (e : Pair n) (x : Cube n) := -(Real.sqrt n)⁻¹ * bond x e.val
def slotCost (n : ℕ) (β : ℝ) := β * (Real.sqrt n)⁻¹

theorem potential_shift (J : Bonds n) (e : Pair n) (t : ℝ) (x : Cube n) :
    potential (shiftJ J e t) x = potential J x + t * edgeD e x := by
  simp [potential,shiftJ,edgeD,add_mul,ite_mul,sum_add_distrib]
  ring

theorem shift_action (β : ℝ) (J : Bonds n) (e : Pair n) (t : ℝ) (p : History n) :
    pathLog (potential (shiftJ J e t)) β p =
    pathLog (potential J) β p + t * pathLog (edgeD e) β p := by
  by_cases h : valid β 0 p.count p.tape
  · rw [act_valid _ p h,act_valid _ p h,act_valid _ p h]
    simp_rw [potential_shift]
    rw [intervalIntegral.integral_add
      (show IntervalIntegrable (fun u => potential J (spinPath p u)) volume 0 β from
        path_integrable _ p.start p.count p.tape _ _)
      ((show IntervalIntegrable (fun u => edgeD e (spinPath p u)) volume 0 β from
        path_integrable _ p.start p.count p.tape _ _).const_mul t),
      intervalIntegral.integral_const_mul]
    ring
  · rw [act_invalid _ p h,act_invalid _ p h,act_invalid _ p h];ring

theorem slot_nn {β : ℝ} (n : ℕ) (hb : 0 ≤ β) : 0 ≤ slotCost n β := by
  unfold slotCost;positivity

theorem score_cap {β : ℝ} (hb : 0 ≤ β) (e : Pair n) (p : History n) :
    |pathLog (edgeD e) β p| ≤ slotCost n β := by
  refine act_cap _ hb (fun x => ?_) p
  simp only [edgeD,bond,s,abs_mul,abs_neg,abs_inv,abs_of_nonneg (Real.sqrt_nonneg _)]
  split <;> split <;> simp

noncomputable def scores (β : ℝ) (p : History n) : List (Pair n) → ℝ
  | [] => 1
  | e::es => pathLog (edgeD e) β p * scores β p es

theorem scores_cap {β : ℝ} (hb : 0 ≤ β) (p : History n) (es : List (Pair n)) :
    |scores β p es| ≤ slotCost n β ^ es.length := by
  induction es with
  | nil => simp [scores]
  | cons e es ih =>
    rw [scores,abs_mul,List.length_cons,pow_succ']
    exact mul_le_mul (score_cap hb e p) ih (abs_nonneg _) (slot_nn _ hb)

theorem scores_meas (β : ℝ) (es : List (Pair n)) :
    Measurable (fun p => scores β p es) := by
  induction es with
  | nil => simp only [scores];exact measurable_const
  | cons e es ih => simp only [scores];exact (pathLog_meas _ _).mul ih

def kernelJet (β : ℝ) (J : Bonds n) (es : List (Pair n)) (p : History n) : ℂ :=
  ↑(Real.exp (pathLog (potential J) β p) * scores β p es)

theorem kj_meas (β : ℝ) (J : Bonds n) (es : List (Pair n)) :
    Measurable (kernelJet β J es) :=
  Complex.continuous_ofReal.measurable.comp
    ((pathLog_meas _ _).exp.mul (scores_meas β es))

theorem kj_le {β : ℝ} (hb : 0 ≤ β) (J : Bonds n) (es : List (Pair n)) (p : History n) :
    ‖kernelJet β J es p‖ ≤ Real.exp (pathLog (potential J) β p) * slotCost n β ^ es.length := by
  rw [kernelJet,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (scores_cap hb p es) (Real.exp_pos _).le

-- REPORTS
end SK
end
end
#check SK.shift_zero
#print axioms SK.shift_zero
#check SK.potential_shift
#print axioms SK.potential_shift
#check SK.shift_action
#print axioms SK.shift_action
#check SK.slot_nn
#print axioms SK.slot_nn
#check SK.score_cap
#print axioms SK.score_cap
#check SK.scores_cap
#print axioms SK.scores_cap
#check SK.scores_meas
#print axioms SK.scores_meas
#check SK.kj_meas
#print axioms SK.kj_meas
#check SK.kj_le
#print axioms SK.kj_le
