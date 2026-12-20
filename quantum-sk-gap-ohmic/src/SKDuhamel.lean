module
public import SKArc

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator
namespace SK

variable {n : ℕ}
open Matrix NormedSpace
variable (d : Cube n → ℝ) (Γ : ℝ) (s t : ℝ) (x y : Cube n)

def propM := exp ((s-t) • ham d Γ)

theorem propM_energy :
    propM d Γ s t = energyExp (ham d Γ) (-((t-s : ℝ) : ℂ)) := by
  unfold propM energyExp
  rw [← Complex.ofReal_neg,neg_sub]
  congr 1

theorem propM_same : propM d Γ s s = 1 := by simp [propM]

theorem propM_join (v : ℝ) : propM d Γ s t * propM d Γ t v = propM d Γ s v := by
  unfold propM
  rw [show s-v = (s-t)+(t-v) by ring,add_smul]
  exact (exp_add_of_commute (((Commute.refl (ham d Γ)).smul_left (s-t)).smul_right (t-v))).symm

theorem eval_deriv {A : ℝ → Mat (Cube n)} {L : Mat (Cube n)}
    {u : ℝ} (h : HasDerivAt A L u) : HasDerivAt (fun v => A v x y) (L x y) u := by
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  have h' := hasDerivAt_iff_tendsto_slope_zero.mp h
  have e := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp
    (show Tendsto (fun v => fun i j => (v⁻¹ • (A (u+v)-A u)) i j)
       (𝓝[≠] (0 : ℝ)) (𝓝 (fun i j => L i j)) from h') x) y
  exact e

theorem propM_deriv (A : Mat (Cube n)) (u : ℝ) :
    HasDerivAt (fun v => (propM d Γ v t * A) x y)
      ((ham d Γ * (propM d Γ u t * A)) x y) u := by
  apply eval_deriv (A := fun v => propM d Γ v t * A)
  have e := (hasDerivAt_exp_smul_const' (ham d Γ) (u-t)).scomp u (h := fun a => a-t)
    ((hasDerivAt_id' u).sub_const t)
  rw [← Matrix.mul_assoc]
  simpa only [Function.comp_def,one_smul,propM] using! e.mul_const A

theorem ham_row (A : Mat (Cube n)) : (ham d Γ * A) x y =
    d x * A x y - Γ * ∑ i, A (Micro.flip i x) y := by
  simp only [ham,D,K,sub_mul,Matrix.smul_mul,Finset.sum_mul,Matrix.sub_apply,
    Matrix.diagonal_mul,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply,X_left]

theorem backward_ode (A : Mat (Cube n)) (u : ℝ) :
    HasDerivAt (fun v => (stay d s v x : ℂ) * (propM d Γ v t * A) x y)
      (-(∑ i, (stay d s u x * Γ : ℝ) * (propM d Γ u t * A) (Micro.flip i x) y)) u := by
  have e := ((((hasDerivAt_id' u).const_sub s).mul_const (d x)).exp.ofReal_comp).mul
    (propM_deriv d Γ t x y A u)
  rw [ham_row] at e
  unfold stay
  convert e using 1 <;> try rfl
  rw [← mul_sum]
  push_cast
  ring

theorem flow_int (A : Mat (Cube n)) (i : Fin n) :
    IntervalIntegrable (fun u => (stay d s u x * Γ : ℝ) *
      (propM d Γ u t * A) (Micro.flip i x) y) volume s t := by
  apply Continuous.intervalIntegrable
  exact (Complex.continuous_ofReal.comp
    (((continuous_const.sub continuous_id).mul continuous_const).rexp.mul continuous_const)).mul
    (continuous_iff_continuousAt.mpr (fun u => (propM_deriv d Γ t _ y A u).continuousAt))

theorem dyson_arc (A : Mat (Cube n)) :
    (propM d Γ s t * A) x y =
      (stay d s t x : ℂ) * A x y +
      ∑ i, ∫ u in s..t, (stay d s u x * Γ : ℝ) *
        (propM d Γ u t * A) (Micro.flip i x) y := by
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := s) (b := t)
    (fun u _ => backward_ode d Γ s t x y A u) (by
      apply IntervalIntegrable.neg
      convert IntervalIntegrable.sum univ (fun i _ => flow_int d Γ s t x y A i) using 1 <;> try rfl
      funext u
      rw [Finset.sum_apply])
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_finsetSum
    (fun i _ => flow_int d Γ s t x y A i),propM_same,one_mul,
    show stay d s s x = 1 by simp [stay],Complex.ofReal_one,one_mul] at e
  exact by linear_combination e

-- REPORTS
end SK
end
end
#check SK.propM_energy
#print axioms SK.propM_energy
#check SK.propM_same
#print axioms SK.propM_same
#check SK.propM_join
#print axioms SK.propM_join
#check SK.eval_deriv
#print axioms SK.eval_deriv
#check SK.propM_deriv
#print axioms SK.propM_deriv
#check SK.ham_row
#print axioms SK.ham_row
#check SK.backward_ode
#print axioms SK.backward_ode
#check SK.flow_int
#print axioms SK.flow_int
#check SK.dyson_arc
#print axioms SK.dyson_arc
