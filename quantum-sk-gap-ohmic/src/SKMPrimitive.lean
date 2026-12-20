module
public import SKMGenerating

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK


variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

variable {x : ReplicaTape} {p : ReplicaPanel m} {d q t L : ℝ}
variable {r : ℕ → ℝ}
variable {M B A : BTable} {c : Pattern m l}

def lossY (u : ℝ) := 1-Real.exp (-u)
def imb (d : ℝ) (j : ℕ) (v : ℝ) := Real.exp (d*v)*lossY v ^ j
def primY (d : ℝ) (j : ℕ) (u : ℝ) := Real.exp (-(d*u)) * ∫ v in (0:ℝ)..u, imb d j v

theorem loss_range {u : ℝ} (h : u ∈ Set.Icc 0 L) : lossY u ∈ Set.Icc 0 (lossY L) :=
  ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr h.1)),
    sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg h.2)) _⟩

theorem imb_cont (d : ℝ) (j : ℕ) : Continuous (imb d j) := by unfold imb lossY;fun_prop

theorem prim_cont (d : ℝ) (j : ℕ) : Continuous (primY d j) := by
  have f := imb_cont d j
  have w : Continuous (fun u => ∫ v in (0:ℝ)..u, imb d j v) :=
    continuous_iff_continuousAt.mpr fun u =>
      (intervalIntegral.integral_hasDerivAt_right (f.intervalIntegrable _ _)
        f.stronglyMeasurable.stronglyMeasurableAtFilter f.continuousAt).continuousAt
  exact (show Continuous (fun u => Real.exp (-(d*u))) by fun_prop).mul w

theorem prim_bound (hd : 0 ≤ d) {u : ℝ} (h : u ∈ Set.Icc 0 L) (j : ℕ) :
    |primY d j u| ≤ L * lossY L ^ j := by
  have p := (loss_range h).1.trans (loss_range h).2
  rw [primY,← intervalIntegral.integral_const_mul]
  have c : Continuous (fun v => Real.exp (-(d*u)) * imb d j v) := continuous_const.mul (imb_cont ..)
  have g (v) (hv : v ∈ Set.Icc (0:ℝ) u) :
      Real.exp (-(d*u)) * imb d j v ∈ Set.Icc 0 (lossY L ^ j) := by
    have a := loss_range (show v ∈ Set.Icc 0 L from ⟨hv.1,hv.2.trans h.2⟩)
    unfold imb
    rw [← mul_assoc,← Real.exp_add]
    have y : Real.exp (-(d*u)+d*v) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [mul_le_mul_of_nonneg_left hv.2 hd])
    exact ⟨mul_nonneg (Real.exp_pos _).le (pow_nonneg a.1 _),
      mul_le_of_le_one_left (pow_nonneg a.1 _) y |>.trans (pow_le_pow_left₀ a.1 a.2 _)⟩
  rw [abs_of_nonneg (intervalIntegral.integral_nonneg h.1 (fun v hv => (g v hv).1))]
  refine (intervalIntegral.integral_mono_on h.1 (c.intervalIntegrable ..)
    (continuous_const.intervalIntegrable ..) (fun v hv => (g v hv).2)).trans ?_
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  exact mul_le_mul_of_nonneg_right h.2 (pow_nonneg p _)

theorem prim_zero (u : ℝ) : primY 0 0 u = u := by simp [primY,imb,intervalIntegral.integral_const]

theorem prim_discount (d u : ℝ) : d * primY d 0 u = 1 - Real.exp (-(d*u)) := by
  have h (v : ℝ) (_ : v ∈ Set.uIcc (0:ℝ) u) :
      HasDerivAt (fun w => Real.exp (d*w)) (d*imb d 0 v) v := by
    exact ((hasDerivAt_id' v).const_mul d).exp.congr_deriv (by simp [imb,mul_comm])
  have a := intervalIntegral.integral_eq_sub_of_hasDerivAt h
    ((continuous_const.mul (imb_cont ..)).intervalIntegrable ..)
  rw [intervalIntegral.integral_const_mul,mul_zero,Real.exp_zero] at a
  rw [primY,mul_left_comm,a,mul_sub,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]

theorem prim_rec (d u : ℝ) (j : ℕ) (hj : 0 < j) :
    lossY u ^ j = j*primY d (j-1) u - (j-d)*primY d j u := by
  have h (v : ℝ) (_ : v ∈ Set.uIcc (0:ℝ) u) :
      HasDerivAt (imb d j) (j*imb d (j-1) v - (j-d)*imb d j v) v := by
    have b := (((hasDerivAt_id' v).neg.exp).const_sub 1).pow j
    refine (((hasDerivAt_id' v).const_mul d).exp.mul b).congr_deriv ?_
    have a : lossY v ^ j = lossY v ^ (j-1) * lossY v := by rw [← pow_succ,Nat.sub_add_cancel hj]
    unfold imb
    rw [a]
    unfold lossY
    simp only [Pi.pow_apply,Pi.neg_apply]
    rw [show (1-Real.exp (-v)) ^ j = _ from a]
    unfold lossY
    ring
  have f : Continuous (fun y => (j:ℝ)*imb d (j-1) y) := (continuous_const (y:=(j:ℝ))).mul (imb_cont d (j-1))
  have g : Continuous (fun y => (j-d)*imb d j y) := (continuous_const (y:=(j:ℝ)-d)).mul (imb_cont d j)
  have a := intervalIntegral.integral_eq_sub_of_hasDerivAt h ((f.sub g).intervalIntegrable ..)
  rw [intervalIntegral.integral_sub (f.intervalIntegrable ..) (g.intervalIntegrable ..),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    show imb d j 0 = 0 by simp [imb,lossY,zero_pow hj.ne'],sub_zero] at a
  unfold primY
  rw [mul_left_comm (j:ℝ),mul_left_comm (↑j-d),← mul_sub,a,imb,← mul_assoc,← Real.exp_add,
    neg_add_cancel,Real.exp_zero,one_mul]

-- REPORTS
end SK
end
end
#check SK.loss_range
#print axioms SK.loss_range
#check SK.imb_cont
#print axioms SK.imb_cont
#check SK.prim_cont
#print axioms SK.prim_cont
#check SK.prim_bound
#print axioms SK.prim_bound
#check SK.prim_zero
#print axioms SK.prim_zero
#check SK.prim_discount
#print axioms SK.prim_discount
#check SK.prim_rec
#print axioms SK.prim_rec
