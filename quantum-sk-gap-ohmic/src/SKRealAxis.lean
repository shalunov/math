module
public import SKRemainder

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {S T : Finset (Fin n)}

open Matrix Complex

theorem phase_pair (H : SpinMat n) (u v : ℂ) (B : SpinMat n) :
    energyExp H u * (energyExp H v * B) = energyExp H (u+v) * B := by
  rw [←Matrix.mul_assoc,energy_join]

theorem rotated_trace (Γ β x : ℝ) (J : Bonds n) (i l m j : Fin n) (r s t : ℝ) :
    expectation Γ β (fun P => Z i * (rot Γ P x r (Z l) * rot Γ P x s (Z m)) *
      rot Γ P x t (Z j)) J =
    four (potential J) Γ β i l m j r (s-r) (t-s) x := by
  rw [expectation,rho,gibbs_formula,Z_trace (basis _ _),Matrix.smul_mul,trace_smul,smul_eq_mul,
    four,div_eq_inv_mul]
  congr 1
  simp only [rot,←Matrix.mul_assoc]
  rw [trace_mul_comm _ (energyExp _ (-(I*x*t)))]
  simp only [Matrix.mul_assoc,phase_pair,ofReal_sub]
  ring_nf

def rayVal (Γ β x : ℝ) (n : ℕ) (h d : ℝ) :=
  if h < d then realMom Γ β x n true h d (h+d) 0 0 0
  else realMom Γ β x n false d h (h+d) 0 0 0

theorem ray_mean (Γ β x : ℝ) (n : ℕ) (h d : ℝ) :
    rayVal Γ β x n h d =
      mean2 (fun i j : Fin n => ∫ J, placed (potential J) Γ β h d i j x ∂bondLaw n) := by
  unfold rayVal placed
  split_ifs <;> simp only [realMom,siteCurve,spins_zero,averaged,rotated_trace,add_sub_cancel_right,
    add_sub_cancel_left,if_true,Bool.false_eq_true,if_false]

variable (Γ x : ℝ) (n : ℕ) {β h d : ℝ} (hb : 0 ≤ β) (hh : 0 ≤ h) (hd : 0 ≤ d)
include hb hh hd
theorem real_integral :
    Integrable (fun J : Bonds n => thermalF (potential J) Γ β h d x) (bondLaw n) ∧
    (∫ J : Bonds n, thermalF (potential J) Γ β h d x ∂bondLaw n) = rayVal Γ β x n h d := by
  have q := mean_integral (fun i j : Fin n => fun J => placed (potential J) Γ β h d i j x)
    (by
      intro i j
      refine (integrable_const (1:ℝ)).mono' (Continuous.aestronglyMeasurable ?_)
        (Eventually.of_forall fun J => placement_strip (potential J) Γ i j hh hd (by simp) (by simpa))
      unfold placed;split_ifs <;> exact four_cont _ _ _ _ _ _ _ _ _ _)
  have e : (fun J : Bonds n => thermalF (potential J) Γ β h d x) =
      fun J => mean2 (fun i j => placed (potential J) Γ β h d i j x) := by
    funext J
    rw [thermalF,mean2,div_eq_inv_mul,sq,mul_inv,mul_assoc] 
  rw [e,ray_mean]
  exact q

theorem real_D :
    Dn n Γ β h d x = (rayVal Γ β x n h d - rayVal Γ β x n 0 d) / 2 := by
  have a := real_integral Γ x n hb hh hd
  have b := real_integral Γ x n hb le_rfl hd
  unfold Dn thermalD
  rw [integral_div,integral_sub a.1 b.1,a.2,b.2]

-- REPORTS
end SK
end
end
#check SK.phase_pair
#print axioms SK.phase_pair
#check SK.rotated_trace
#print axioms SK.rotated_trace
#check SK.ray_mean
#print axioms SK.ray_mean
#check SK.real_integral
#print axioms SK.real_integral
#check SK.real_D
#print axioms SK.real_D
