module
public import SKUnmarkedCap

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {m n : ℕ} {β Γ : ℝ}

theorem exp_step_bound {a : ℝ} (ha : 0 ≤ a) :
    2 * (1 - Real.exp (-a)) ≤ a * (1 + Real.exp (-a)) := by
  let f := fun x : ℝ => x + (x+2)*Real.exp (-x)
  have hd (x : ℝ) : HasDerivAt f (1-(x+1)*Real.exp (-x)) x := by
    convert (hasDerivAt_id' x).add (((hasDerivAt_id' x).add_const 2).mul
      (hasDerivAt_id' x).neg.exp) using 1
    all_goals first | rfl | (simp only [Pi.neg_apply]; ring)
  have hm : Monotone f := by
    apply monotone_of_hasDerivAt_nonneg hd
    intro x
    change (0:ℝ) ≤ 1-(x+1)*Real.exp (-x)
    rw [sub_nonneg,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),one_mul]
    exact Real.add_one_le_exp _
  have h := hm ha
  simp [f] at h
  linarith

theorem exponential_rectangle {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a+b)*(1 - Real.exp (-a))*(1 - Real.exp (-b)) ≤
      a*b*(1-Real.exp (-a)*Real.exp (-b)) := by
  have p (x : ℝ) (u : 0 ≤ x) : 0 ≤ 1-Real.exp (-x) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr u))
  have l := mul_le_mul_of_nonneg_right (exp_step_bound ha) (mul_nonneg hb (p _ hb))
  have r := mul_le_mul_of_nonneg_right (exp_step_bound hb) (mul_nonneg ha (p _ ha))
  linarith only [l,r]

theorem folded_deficit (hb : 0 < β) {w t : ℝ} (hw : 0 ≤ w) (ht : t ∈ Icc 0 β) :
    1 - SK.thermal β t w ≤ t*(β-t)/β * Micro.tilt β w := by
  have h := exponential_rectangle (mul_nonneg ht.1 hw) (mul_nonneg (sub_nonneg.mpr ht.2) hw)
  rw [show t*w+(β-t)*w=β*w by ring,← Real.exp_add,show -(t*w) + -((β-t)*w) = -β*w by ring] at h
  rcases hw.eq_or_lt with e|p
  · subst w; simp [thermal_zero,Micro.tilt]
  have a : β*(1-Real.exp (-(t*w)))*(1-Real.exp (-((β-t)*w))) ≤
      t*(β-t)*(w + Real.exp (-β*w)*(-w)) := by
    apply le_of_mul_le_mul_right _ p
    linarith only [h]
  have j := tilt_identity β w
  rw [j] at a
  have u : Real.exp (-(t*w))*Real.exp (-((β-t)*w)) = Real.exp (-β*w) := by
    rw [← Real.exp_add];congr 1;ring
  unfold SK.thermal
  rw [neg_mul t,neg_mul (β-t)]
  have l : 0 < 1 + Real.exp (-β*w) := by positivity
  rw [div_mul_eq_mul_div,le_div_iff₀ hb,sub_mul,one_mul,div_mul_eq_mul_div,
    sub_div' l.ne',div_le_iff₀ l]
  linarith only [a,congrArg (fun x => β*x) u]

-- REPORTS
end SK
end
end
#check SK.exp_step_bound
#print axioms SK.exp_step_bound
#check SK.exponential_rectangle
#print axioms SK.exponential_rectangle
#check SK.folded_deficit
#print axioms SK.folded_deficit
