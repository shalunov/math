module
public import SKClonePhysicalBridgeTerminalFloor
public import SKClonePhysicalBridgeStepDensity
public import Mathlib.Probability.Distributions.Gaussian.Basic

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral Finset
open scoped ENNReal NNReal Classical BigOperators
namespace SK

/-- A centered physical Gaussian heat step preserves a global affine
lower barrier, including the zero-mass expectation step. -/
theorem clone_bridge_heat_affine_floor {F : ℝ→ℝ} {C : ℝ}
    (hF : controlledLog C F) {a : ℝ} (ha : 0≤a) (r b L : ℝ)
    (h : ∀ y,b*y-L≤F y) (x : ℝ) :
    b*x-L≤massStep a r F x := by
  let R := gaussianReal 0 1
  let g := fun z : ℝ=>b*x-L+(b*r)*z
  have hId : Integrable (fun z : ℝ=>z) R := by
    apply memLp_one_iff_integrable.mp
    change MemLp id 1 (gaussianReal 0 1)
    exact memLp_id_gaussianReal (μ:=0) (v:=1) 1
  have hg : Integrable g R := (integrable_const _).add (hId.const_mul _)
  have hG (z : ℝ) : g z≤F (x+r*z) := by
    have hh := h (x+r*z)
    unfold g
    linarith only [hh]
  rcases ha.eq_or_lt with hzero|hpos
  · subst a
    rw [← draw_heat hF.1 0 r x,logDraw,if_pos rfl]
    have e : (∫ z,g z ∂R)=b*x-L := by
      unfold g
      rw [integral_add (integrable_const _) (hId.const_mul _),integral_const,integral_const_mul]
      change (_:ℝ)+(b*r)*(∫ z : ℝ,z ∂gaussianReal 0 1)=_
      rw [integral_id_gaussianReal,probReal_univ]
      ring
    rw [← e]
    exact integral_mono hg (light_int (heat_light_one hF r x)) hG
  · have hgeom (z : ℝ) :
        Real.exp (a*g z)=Real.exp (a*(b*x-L))*Real.exp ((a*b*r)*z) := by
      rw [← Real.exp_add]
      congr 1
      unfold g
      ring
    have e : (∫ z,Real.exp (a*g z) ∂R)=Real.exp (a*(b*x-L))*Real.exp ((a*b*r)^2/2) := by
      simp_rw [hgeom]
      rw [integral_const_mul]
      have k := congrFun (mgf_fun_id_gaussianReal (μ:=0) (v:=1)) (a*b*r)
      change (∫ z : ℝ,Real.exp ((a*b*r)*z) ∂R)=_ at k
      rw [k]
      simp
    have hi : Integrable (fun z=>Real.exp (a*g z)) R := by
      simp_rw [hgeom]
      exact (integrable_exp_mul_gaussianReal (μ:=0) (v:=1) _).const_mul _
    have hM : (∫ z,Real.exp (a*F (x+r*z)) ∂R)=Real.exp (a*massStep a r F x) := by
      rw [log_draw_mgf (heat_light_one hF r x) a,draw_heat hF.1 a r x]
    apply (mul_le_mul_iff_of_pos_left hpos).mp
    apply Real.exp_le_exp.mp
    calc
      _ ≤ Real.exp (a*(b*x-L))*Real.exp ((a*b*r)^2/2) :=
        le_mul_of_one_le_right (Real.exp_pos _).le (Real.one_le_exp_iff.mpr (by positivity))
      _ = ∫ z,Real.exp (a*g z) ∂R := e.symm
      _ ≤ ∫ z,Real.exp (a*F (x+r*z)) ∂R := integral_mono hi ((heat_light_one hF r x).2 a)
        (fun z=>Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hG z) ha))
      _ = _ := hM

theorem clone_bridge_heat_absolute_floor {F : ℝ→ℝ} {C : ℝ}
    (hF : controlledLog C F) {a : ℝ} (ha : 0≤a) (r L : ℝ)
    (h : ∀ y,|y|-L≤F y) (x : ℝ) : |x|-L≤massStep a r F x := by
  by_cases hx : 0≤x
  · rw [abs_of_nonneg hx]
    simpa only [one_mul] using clone_bridge_heat_affine_floor hF ha r 1 L
      (fun y=>by simpa only [one_mul] using (sub_le_sub_right (le_abs_self y) L).trans (h y)) x
  · rw [abs_of_neg (lt_of_not_ge hx)]
    simpa only [neg_one_mul] using clone_bridge_heat_affine_floor hF ha r (-1) L
      (fun y=>by simpa only [neg_one_mul] using (sub_le_sub_right (neg_le_abs y) L).trans (h y)) x

/-- At every column on the actual cutoff ladder the absolute barrier
is independent of the mesh length or the positive chosen cutoff. -/
theorem clone_bridge_every_suffix_absolute_floor {F : ℝ→ℝ} {C : ℝ}
    (hF : controlledLog C F) (w : ℕ→ℝ) (hw : ∀ i,0≤w i) (r L : ℝ)
    (h : ∀ y,|y|-L≤F y) (n i : ℕ) (x : ℝ) :
    |x|-L≤suffix F w r n i x := by
  unfold suffix
  let w' := fun j=>w (j+i)
  change |x|-L≤heatTower w' (fun _=>r) (n-i) F x
  generalize n-i=m
  have hMono : ∀ j,0≤w' j := fun j=>hw _
  clear n
  induction m generalizing F C with
  | zero => exact h x
  | succ m ih =>
    exact ih (heat_step_bound hF r (hMono m))
      (fun y=>clone_bridge_heat_absolute_floor hF (hMono m) r L h y)

end SK
end
end
#print axioms SK.clone_bridge_heat_affine_floor
#print axioms SK.clone_bridge_heat_absolute_floor
#print axioms SK.clone_bridge_every_suffix_absolute_floor
