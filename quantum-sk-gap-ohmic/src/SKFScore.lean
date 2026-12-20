module
public import SKFWeighted

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l b : ℕ} {Γ β γ p d a s t u v B C : ℝ} {X D : Kern}
variable {α : Measure ↥Band} {w r : ℕ → ℝ} {c : LeafCode m}
variable {I J P : Type} [Fintype I] [Fintype J] [MeasurableSpace P]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}
variable {F G : ℝ → ℝ}
variable {q : ℝ} {z : ↥Band} {hb : 0 < β}


def transportCell (F : ℝ → ℝ) (d s : ℝ) (G : ℝ → ℝ) (x : ℝ) :=
  ∫ z, G (x+s*z) ∂heatDraw F d s x

def weightedDiff (F : ℝ → ℝ) (d : ℝ) (G : ℝ → ℝ) (x : ℝ) :=
  deriv G x + d * deriv F x * G x

theorem scored_eq (h : controlledLog C F) (G : ℝ → ℝ) (d s x : ℝ) :
    scored (massStep d s F) d (transportCell F d s G) x =
      ∫ z, scored F d G (x+s*z) ∂gaussianReal 0 1 := by
  rw [scored,transportCell,heatDraw,tilt_test (heat_light_one h s x),freeMoment,draw_heat h.1,
    mul_div_cancel₀ _ (Real.exp_pos _).ne']
  rfl

theorem weighted_at (h : heatSmooth F) (j : Differentiable ℝ G) (d x : ℝ) :
    HasDerivAt (scored F d G) (scored F d (weightedDiff F d G) x) x := by
  have v := (((jet_slope (h x)).const_mul d).exp.mul (j x).hasDerivAt)
  change HasDerivAt (scored F d G) _ x at v
  convert v using 1
  simp [scored,weightedDiff];ring

theorem scored_slope (h : controlledLog C F) (l : unitSlope F) (a : heatSmooth F)
    (p : d ∈ Set.Icc (0:ℝ) 1) (j : Differentiable ℝ G)
    (g : Tame G) (q : ∀ y, |weightedDiff F d G y| ≤ B) (s x : ℝ) :
    HasDerivAt (scored (massStep d s F) d (transportCell F d s G))
      (scored (massStep d s F) d (transportCell F d s (weightedDiff F d G)) x) x := by
  let V := fun (u z : ℝ) => scored F d G (u+s*z)
  let W := fun (u z : ℝ) => scored F d (weightedDiff F d G) (u+s*z)
  obtain ⟨m,L,o⟩ := g
  have r (u) : Measurable (V u) :=
    (measurable_const.mul (heat_light_one h s u).1).exp.mul
      (m.comp (measurable_const.add (measurable_const.mul measurable_id)))
  have t : Measurable (weightedDiff F d G) := by unfold weightedDiff;fun_prop
  have i : Integrable (V x) (gaussianReal 0 1) := ((heat_light_one h s x).2 d).mul_bdd
    (c:=L) (m.comp (measurable_const.add (measurable_const.mul measurable_id))).aestronglyMeasurable
    (Eventually.of_forall fun z => (Real.norm_eq_abs _).trans_le (o _))
  rw [show scored (massStep d s F) d (transportCell F d s G) =
    fun u => ∫ z, V u z ∂gaussianReal 0 1 from funext (scored_eq h G _ _),scored_eq h]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=V) (F':=W)
    (Metric.ball_mem_nhds x one_pos) (Eventually.of_forall fun u => (r u).aestronglyMeasurable)
    i (((measurable_const.mul (heat_light_one h s x).1).exp.mul
      (t.comp (measurable_const.add (measurable_const.mul measurable_id)))).aestronglyMeasurable)
    (Eventually.of_forall fun z u hu => ?_)
    ((((heat_light_one h s x).2 d).mul_const (Real.exp 1)).mul_const B)
    (Eventually.of_forall fun z u _ => ?_)).2
  · have hx : |u-x| < 1 := by simpa [Real.dist_eq] using hu
    have y := l (u+s*z) (x+s*z)
    rw [add_sub_add_right_eq_sub] at y
    change ‖Real.exp (d*F (u+s*z))*weightedDiff F d G (u+s*z)‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul,Real.abs_exp,←Real.exp_add]
    exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [p.1,p.2])) (q _) (abs_nonneg _)
      (Real.exp_pos _).le
  simpa [Function.comp_def,V,W] using
    (weighted_at a j d (u+s*z)).comp u ((hasDerivAt_id' u).add_const (s*z))

-- REPORTS
end SK
end
end
#check SK.scored_eq
#print axioms SK.scored_eq
#check SK.weighted_at
#print axioms SK.weighted_at
#check SK.scored_slope
#print axioms SK.scored_slope
