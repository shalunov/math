module
public import SKJets

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {S T : Finset (Fin n)}

open Matrix Complex
variable {Γ β : ℝ}
abbrev SpinMat (n : ℕ) := Mat (Cube n)
def rot (Γ : ℝ) (J : Bonds n) (x u : ℝ) (A : SpinMat n) :=
  energyExp (ham (potential J) Γ) (I*x*u) * A * energyExp (ham (potential J) Γ) (-(I*x*u))

theorem energy_cancel (A : SpinMat n) (z : ℂ) :
    energyExp A (-z) * energyExp A z = 1 := by
  rw [energy_join,neg_add_cancel];simp [energyExp]

theorem rot_zero (Γ : ℝ) (J : Bonds n) (x : ℝ) (A : SpinMat n) : rot Γ J x 0 A = A := by
  simp [rot,energyExp]

theorem rot_mul (Γ : ℝ) (J : Bonds n) (x u : ℝ) (A B : SpinMat n) :
    rot Γ J x u (A*B) = rot Γ J x u A * rot Γ J x u B := by
  simp only [rot,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (energyExp _ (-_)) (energyExp _ _),energy_cancel,one_mul]

theorem rot_star (Γ : ℝ) (J : Bonds n) (x u : ℝ) (A : SpinMat n) :
    star (rot Γ J x u A) = rot Γ J x u (star A) := by
  have e := phase_iso (basis (potential J) Γ) (z := I*x*u) (by simp)
  have f := left_inv_eq_right_inv e (mul_eq_one_comm.mp (energy_cancel _ _))
  have g := congrArg star f
  rw [star_star] at g
  rw [rot,star_mul,star_mul,g.symm,f,rot,Matrix.mul_assoc]

theorem rot_iso (Γ : ℝ) (J : Bonds n) (x u : ℝ) {A : SpinMat n} (h : star A * A = 1) :
    star (rot Γ J x u A) * rot Γ J x u A = 1 := by
  rw [rot_star,←rot_mul,h,rot,mul_one]
  exact mul_eq_one_comm.mp (energy_cancel _ _)

theorem rot_sq (Γ β : ℝ) (J : Bonds n) (x u : ℝ) (A : SpinMat n) :
    energySq (basis (potential J) Γ) β (rot Γ J x u A) =
      energySq (basis (potential J) Γ) β A := by
  rw [energySq,rot_star,←rot_mul,energySq]
  change (trace (gibbs (basis (potential J) Γ) β * rot Γ J x u _)).re = (trace (gibbs (basis (potential J) Γ) β * _)).re
  rw [gibbs_formula,rot,Matrix.smul_mul,Matrix.smul_mul,trace_smul,trace_smul,
    ← Matrix.mul_assoc _ _ (energyExp _ (-_)), trace_mul_comm _ (energyExp _ (-_)),
    ← Matrix.mul_assoc,← Matrix.mul_assoc,energy_join,energy_join]
  ring_nf

theorem rot_deriv (Γ : ℝ) (J : Bonds n) (x u : ℝ) (A : SpinMat n) :
    HasDerivAt (fun v : ℝ => rot Γ J x v A) ((I*x) • rot Γ J x u (delta Γ J A)) u := by
  let H := ham (potential J) Γ
  have e (y v : ℝ) : v • ((I*y) • H) = ((I*y*v : ℂ) • H) := by
    rw [←smul_assoc,Complex.real_smul,mul_comm]
  have q := ((hasDerivAt_exp_smul_const ((I*x) • H) u).mul_const A).mul
    (hasDerivAt_exp_smul_const' ((I*(-x:ℝ)) • H) u)
  simp only [e] at q
  simp only [ofReal_neg,mul_neg,neg_mul] at q
  convert q using 1 <;> try rfl
  unfold rot delta energyExp H
  simp only [Matrix.mul_assoc,Matrix.mul_smul,Matrix.smul_mul,neg_smul,neg_mul,mul_neg,
    add_mul,mul_add,smul_add,smul_neg,sub_eq_add_neg]

  rfl

-- REPORTS
end SK
end
end
#check SK.energy_cancel
#print axioms SK.energy_cancel
#check SK.rot_zero
#print axioms SK.rot_zero
#check SK.rot_mul
#print axioms SK.rot_mul
#check SK.rot_star
#print axioms SK.rot_star
#check SK.rot_iso
#print axioms SK.rot_iso
#check SK.rot_sq
#print axioms SK.rot_sq
#check SK.rot_deriv
#print axioms SK.rot_deriv
