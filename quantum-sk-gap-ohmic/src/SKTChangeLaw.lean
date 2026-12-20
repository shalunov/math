module
public import SKTClockTest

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


def tiltCost (M : ℝ → ℝ) (d p : ℝ) :=
  (2*p-d)*M (2*p-d) + d*M d - 2*p*M p

omit [IsProbabilityMeasure μ] in
theorem tilt_exp (a : lightLog μ f) (_b : lightLog μ g) (d : ℝ) :
    (∫ y, Real.exp (g y) ∂logTilt μ d f) =
      ∫ y, Real.exp (d*(f y-freeMoment μ f d)+g y) ∂μ := by
  rw [logTilt,integral_withDensity_eq_integral_toReal_smul
    (f:=fun y => ENNReal.ofReal (Real.exp (d*(f y-logDraw μ d f))))
    (measurable_const.mul (a.1.sub measurable_const)).exp.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le,← Real.exp_add]
  rfl

theorem green_exp (a : lightLog μ f) (d p z : ℝ) :
    (∫ y, Real.exp ((2*p-d)*f y + (2*z+d*freeMoment μ f d-2*p*freeMoment μ f p)) ∂μ) =
      Real.exp (2*z + tiltCost (freeMoment μ f) d p) := by
  conv_lhs => arg 2; ext y; rw [Real.exp_add]
  rw [integral_mul_const,log_draw_mgf a,← Real.exp_add]
  congr 1
  unfold tiltCost freeMoment
  ring

omit [IsProbabilityMeasure μ] in
theorem light_mul (a : lightLog μ f) (d : ℝ) :
    lightLog μ (fun y => d*f y) := by
  refine ⟨measurable_const.mul a.1, fun t => ?_⟩
  simp_rw [← mul_assoc t d]
  exact a.2 _

omit [IsProbabilityMeasure μ] in
theorem light_exp_int (a : lightLog μ f) : Integrable (fun y => Real.exp (f y)) μ := by
  simpa using a.2 1

theorem two_tilts (a : lightLog μ f) (b : lightLog μ g) (d p z : ℝ) :
    2*Real.exp z*(∫ y, Real.exp (g y) ∂logTilt μ p f) ≤
    (∫ y, Real.exp (2*g y) ∂logTilt μ d f) + Real.exp (2*z+tiltCost (freeMoment μ f) d p) := by
  rw [tilt_exp a b,tilt_exp a (light_mul b 2),← green_exp a d p z,← integral_const_mul]
  have i (c : ℝ) := light_mul (light_add a (light_const μ (-freeMoment μ f c))) c
  have k := light_exp_int (light_add (i p) b)
  have l := light_exp_int (light_add (i d) (light_mul b 2))
  simp only [← sub_eq_add_neg] at k l
  rw [← integral_add l (light_exp_int (light_add (light_mul a (2*p-d)) (light_const μ _)))]
  apply integral_mono (k.const_mul _) (l.add (light_exp_int
    (light_add (light_mul a (2*p-d)) (light_const μ _))))
  intro y
  dsimp only
  let A := d*(f y-freeMoment μ f d)+2*g y
  let B := (2*p-d)*f y+(2*z+d*freeMoment μ f d-2*p*freeMoment μ f p)
  have j := convexOn_exp.2 (Set.mem_univ A) (Set.mem_univ B) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul, show 1/2*A + 1/2*B = z+(p*(f y-freeMoment μ f p)+g y) by
    unfold A B;ring] at j
  rw [Real.exp_add] at j
  change _ ≤ Real.exp A + Real.exp B
  linarith

-- REPORTS
end SK
end
end
#check SK.tilt_exp
#print axioms SK.tilt_exp
#check SK.green_exp
#print axioms SK.green_exp
#check SK.light_mul
#print axioms SK.light_mul
#check SK.light_exp_int
#print axioms SK.light_exp_int
#check SK.two_tilts
#print axioms SK.two_tilts
