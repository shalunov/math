module
public import SKStein

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator
namespace SK

variable {n : ℕ}
open ProbabilityTheory
theorem refresh_int (e : Pair n) {f : Bonds n → ℂ} (h : Integrable f (bondLaw n)) :
    (∫ J, f J ∂bondLaw n) =
      ∫ J, ∫ x, f (resample e (J,x)) ∂gaussianReal 0 1 ∂bondLaw n := by
  have hm := resample_law e
  have ha := h.aestronglyMeasurable
  rw [← hm.map_eq] at ha
  exact (show (∫ J, f J ∂bondLaw n) =
    ∫ p, (f ∘ resample e) p ∂(bondLaw n).prod (gaussianReal 0 1) by
      simpa only [hm.map_eq,Function.comp_apply] using integral_map hm.measurable.aemeasurable ha).trans
    (integral_prod _ (hm.integrable_comp_of_integrable h))

theorem bond_parts (e : Pair n) {f g : Bonds n → ℂ}
    (df : ∀ J, HasDerivAt (fun t => f (shiftJ J e t)) (g J) 0)
    (hf : Integrable f (bondLaw n)) (hg : Integrable g (bondLaw n))
    (hp : Integrable (fun J => (J e : ℂ) * f J) (bondLaw n)) :
    (∫ J, (J e : ℂ) * f J ∂bondLaw n) = ∫ J, g J ∂bondLaw n := by
  have hm := resample_law e
  rw [refresh_int e hp,refresh_int e hg]
  apply integral_congr_ae
  filter_upwards [(hm.integrable_comp_of_integrable hf).prod_right_ae,
    (hm.integrable_comp_of_integrable hg).prod_right_ae,
    (hm.integrable_comp_of_integrable hp).prod_right_ae] with J a b c
  have u (x : ℝ) : resample e (J,x) e = x := if_pos rfl
  simp only [Function.comp_apply,u] at a b c ⊢
  apply stein _ a b c
  intro x
  have q := df (resample e (J,x))
  have r : HasDerivAt (fun t => t-x) 1 x := (hasDerivAt_id' x).sub_const x
  rw [← sub_self x] at q
  have r' := q.scomp x (h := fun t => t-x) r
  simpa only [Function.comp_def,show ∀ t, shiftJ (resample e (J,x)) e (t-x) =
    resample e (J,t) by
      intro t;funext i;by_cases h : i = e <;> simp [shiftJ,resample,h],one_smul] using r'

noncomputable def monom (J : Bonds n) : List (Pair n) → ℂ
  | [] => 1
  | e::es => J e * monom J es

theorem monom_lp (es : List (Pair n)) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun J => monom J es) p (bondLaw n) := by
  induction es generalizing p with
  | nil => simp only [monom];exact memLp_const _
  | cons e es ih =>
    have hq : 2*p ≠ ∞ := ENNReal.mul_ne_top (by norm_num) hp
    have he : MemLp (fun J : Bonds n => J e) (2*p) (bondLaw n) :=
      (memLp_id_gaussianReal' (μ := 0) (v := 1) _ hq).comp_measurePreserving
        (measurePreserving_eval _ e)
    have : ENNReal.HolderTriple (2*p) (2*p) p := by
      constructor
      rw [← two_mul,ENNReal.mul_inv (by simp) (by simp),← mul_assoc,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_mul]
    simp only [monom]
    exact he.ofReal.fun_mul (r := p) (ih _ hq)

-- REPORTS
end SK
end
end
#check SK.refresh_int
#print axioms SK.refresh_int
#check SK.bond_parts
#print axioms SK.bond_parts
#check SK.monom_lp
#print axioms SK.monom_lp
