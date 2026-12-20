module
public import SKTDiscount

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l b : ℕ} {Γ β γ p d a s t u v B C : ℝ} {X D : Kern}
variable {α : Measure ↥Band} {w r : ℕ → ℝ} {c : LeafCode m}
variable {I J P : Type} [Fintype I] [Fintype J] [MeasurableSpace P]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}


variable {F : ℝ → ℝ}

theorem heat_vec_light (h : controlledLog C F) (s : ℝ) (x : Fin n → ℝ) (B : ℝ) :
    lightLog (white (Fin n)) (fun z => (∑ i, F (x i + s*z i)) + B) := by
  apply light_add _ (light_const _ _)
  apply light_sum
  intro i
  have e : lightLog (white (Fin n)) (fun z => s*z i) := by
    simpa [ite_mul] using light_wind (fun j => if i=j then s else 0)
  exact light_dom (B:=C) (light_add (light_const _ (x i)) e)
    (h.1.comp (measurable_const.add (measurable_const.mul (measurable_pi_apply _))))
    (fun _ => h.2 _)

theorem heat_vec_mean (h : controlledLog C F) (s : ℝ) (x : Fin n → ℝ) (B : ℝ) :
    (∫ z, (∑ i, F (x i+s*z i)) + B ∂white (Fin n)) =
      (∑ i, massStep 0 s F (x i)) + B := by
  have j (i) := mark_slice (private_major C |s|) (heat_control h s) (x i)
  have a (i) := measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i
  have b (i) : Integrable (fun z => F (x i+s*z i)) (white (Fin n)) :=
    ((a i).integrable_comp (j i).aestronglyMeasurable).mpr (j i)
  rw [integral_add (integrable_finsetSum _ (fun i _ => b i)) (integrable_const _),
    integral_finsetSum _ (fun i _ => b i),integral_const,probReal_univ,one_smul,
    ← gaussian_branch h.1]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [logBranch,if_pos rfl]
  exact sampled_integral (a i) (h.1.comp (measurable_const.add (measurable_const.mul measurable_id)))

theorem heat_vec_exp (h : controlledLog C F) (s : ℝ) (x : Fin n → ℝ) (B : ℝ) (p : d ≠ 0) :
    (∫ z, Real.exp (d*((∑ i, F (x i+s*z i)) + B)) ∂white (Fin n)) =
    Real.exp (d*((∑ i, massStep d s F (x i))+B)) := by
  simp_rw [mul_add d,Real.exp_add,Finset.mul_sum,Real.exp_sum]
  rw [integral_mul_const,white,integral_fintype_prod_eq_prod
    (fun i z => Real.exp (d*F (x i+s*z))),← gaussian_branch h.1]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [logBranch,if_neg p,mul_div_cancel₀ _ p,
    Real.exp_log (integral_exp_pos (mark_exp_slice (private_major C |s|) (heat_control h s) d (x i)))]
  rfl

theorem heat_vec_cap {Q : Type} [MeasurableSpace Q] (ν : Measure Q) [IsProbabilityMeasure ν]
    (h : controlledLog C F) (s : ℝ) (x : Fin n → ℝ) {T : (Fin n → ℝ) × Q → ℝ}
    (e : lightLog ((white (Fin n)).prod ν) T)
    (q : ∀ z, logCap ν d (fun y => T (z,y)) ((∑ i, F (x i+s*z i)) + B)) :
    logCap ((white (Fin n)).prod ν) d T ((∑ i, massStep d s F (x i))+B) := by
  simp only [logCap] at *
  split_ifs with v
  · subst d
    simp only at q
    rw [integral_prod _ (light_int e),← heat_vec_mean h]
    exact integral_mono (light_int e).integral_prod_left (light_int (heat_vec_light h s x B)) q
  simp only [if_neg v] at q
  rw [integral_prod _ (e.2 d),← heat_vec_exp h _ _ _ v]
  exact integral_mono (e.2 d).integral_prod_left ((heat_vec_light h s x B).2 d) q

-- REPORTS
end SK
end
end
#check SK.heat_vec_light
#print axioms SK.heat_vec_light
#check SK.heat_vec_mean
#print axioms SK.heat_vec_mean
#check SK.heat_vec_exp
#print axioms SK.heat_vec_exp
#check SK.heat_vec_cap
#print axioms SK.heat_vec_cap
