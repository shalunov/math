module
public import SKTMassAnalytic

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


theorem tilt_integral (a : lightLog μ f) (d : ℝ) :
    (∫ y, f y ∂logTilt μ d f) = deriv (cgf f μ) d := by
  rw [logTilt,integral_withDensity_eq_integral_toReal_smul
    (f:=fun y => ENNReal.ofReal (Real.exp (d*(f y-logDraw μ d f))))
    (measurable_const.mul (a.1.sub measurable_const)).exp.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),deriv_cgf (light_interior a d)]
  simp only [smul_eq_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le]
  simp only [mul_sub,
    Real.exp_sub,div_mul_eq_mul_div,integral_div,mgf,log_draw_mgf a,mul_comm (f _)]

def massResponse (μ : Measure P) (f : P → ℝ) (d : ℝ) :=
  if d = 0 then ((∫ y, f y ^ 2 ∂μ) - (∫ y, f y ∂μ)^2)/2
  else ((∫ y, f y ∂logTilt μ d f) - logDraw μ d f) / d

theorem moment_derivative (a : lightLog μ f) (d : ℝ) :
    HasDerivAt (freeMoment μ f) (massResponse μ f d) d := by
  by_cases p : d = 0
  · subst d; rw [massResponse,if_pos rfl]; exact moment_zero_deriv a
  rw [massResponse,if_neg p,tilt_integral a,moment_first a]
  change HasDerivAt _ ((freeMoment μ f d+d*deriv (freeMoment μ f) d-freeMoment μ f d)/d) _
  rw [add_sub_cancel_left,mul_div_cancel_left₀ _ p]
  exact (moment_diff a d).hasDerivAt

theorem cell_variation (h : controlledLog C F) (d s x : ℝ) :
    HasDerivAt (fun p => massStep p s F x)
      (massResponse (gaussianReal 0 1) (fun z => F (x+s*z)) d) d := by
  have a := moment_derivative (heat_light_one h s x) d
  unfold freeMoment at a
  simp_rw [draw_heat h.1] at a
  exact a

theorem cell_segment_variation (h : controlledLog C F) (d b s x : ℝ) :
    HasDerivAt (fun e => massStep ((1-e)*d+e*b) s F x)
      ((b-d)*massResponse (gaussianReal 0 1) (fun z => F (x+s*z)) d) 0 := by
  have a := ((((hasDerivAt_id' (0:ℝ)).const_sub 1).mul_const d).add
      ((hasDerivAt_id' (0:ℝ)).mul_const b))
  have p := (cell_variation h ((1-0)*d+0*b) s x).comp 0 a
  simp only [Function.comp_def,sub_zero,one_mul,zero_mul,add_zero,
    neg_mul,Pi.add_apply,neg_add_eq_sub] at p
  rw [mul_comm];exact p

theorem moved_cell [IsProbabilityMeasure α] (u : ↥Band) (k j : ℕ) (a : t ∈ Set.Icc (0:ℝ) 1) :
    slabMass (pointMove α u t) k j =
      (1-t)*slabMass α k j + t*(if u.val < level k (j+1) then 1 else 0) := by
  have m : MeasurableSet {z : ↥Band | z.val < level k (j+1)} :=
    measurableSet_lt measurable_subtype_coe measurable_const
  simp only [slabMass,pointMove,Measure.real_def,Measure.add_apply,Measure.smul_apply,smul_eq_mul,
    Measure.dirac_apply' _ m, Set.indicator, Set.mem_ofPred_eq,Pi.one_apply]
  rw [ENNReal.toReal_add (by finiteness) (by split_ifs <;> finiteness),
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal a.1,
    ENNReal.toReal_ofReal (sub_nonneg.mpr a.2)]
  split_ifs <;> simp

-- REPORTS
end SK
end
end
#check SK.tilt_integral
#print axioms SK.tilt_integral
#check SK.moment_derivative
#print axioms SK.moment_derivative
#check SK.cell_variation
#print axioms SK.cell_variation
#check SK.cell_segment_variation
#print axioms SK.cell_segment_variation
#check SK.moved_cell
#print axioms SK.moved_cell
