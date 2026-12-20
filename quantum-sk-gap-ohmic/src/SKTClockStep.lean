module
public import SKTCellAsymptotic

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


theorem heat_test_meas (h : controlledLog C F) (a : Measurable G) (hd : 0 ≤ d) (s : ℝ) :
    Measurable (fun x => ∫ y, G (x+s*y) ∂heatDraw F d s x) := by
  have e (x) : (∫ y, G (x+s*y) ∂heatDraw F d s x) =
      ∫ y, Real.exp (d*(F (x+s*y)-massStep d s F x))*G (x+s*y) ∂gaussianReal 0 1 := by
    rw [heatDraw,logTilt,integral_withDensity_eq_integral_toReal_smul
      (f:=fun y => ENNReal.ofReal (Real.exp (d*(F (x+s*y)-
        logDraw (gaussianReal 0 1) d (fun z => F (x+s*z))))))
      (by have := h.1; fun_prop) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [draw_heat h.1,ENNReal.toReal_ofReal (Real.exp_pos _).le,smul_eq_mul]
  simp_rw [e]
  have b : Measurable (massStep d s F) := (heat_step_bound h s hd).1
  exact (show Measurable (fun p : ℝ × ℝ =>
    Real.exp (d*(F (p.1+s*p.2)-massStep d s F p.1))*G (p.1+s*p.2)) by
    have := h.1; fun_prop).stronglyMeasurable.integral_prod_right.measurable

def clockCell (F : ℝ → ℝ) (s d b x : ℝ) :=
  (b-d)*(s^2*(deriv F x ^ 2/2))

def clockTower (F : ℝ → ℝ) (s : ℝ) : ℕ → massPath → ℝ → ℝ
  := Nat.rec (motive:=fun _ => massPath → ℝ → ℝ) (fun _ _ => 0) fun l child W x =>
    let G := heatTower (shiftSeq (W 0)) (fun _ => s) l F
    clockCell G s (W 0 0) (W 1 0) x +
      ∫ y, child (shiftMassPath W) (x+s*y) ∂heatDraw G (W 0 0) s x

def affineMass (W : massPath) :=
  (∀ i, ∀ t ∈ Set.Icc (0:ℝ) 1, W t i = (1-t)*W 0 i + t*W 1 i) ∧
  ∀ i, ∀ t ∈ Set.Icc (0:ℝ) 1, W t i ∈ Set.Icc (0:ℝ) 1

theorem affine_down {W : massPath} (h : affineMass W) : affineMass (shiftMassPath W) :=
  ⟨fun i => h.1 (i+1),fun i => h.2 (i+1)⟩

theorem clock_cell_bound (j : heatSmooth F) (a : d ∈ Set.Icc (0:ℝ) 1)
    (b : B ∈ Set.Icc (0:ℝ) 1) (s x : ℝ) : |clockCell F s d B x| ≤ s^2 := by
  rw [clockCell,abs_mul,abs_of_nonneg (by positivity : 0 ≤ s^2 * (deriv F x ^ 2/2))]
  apply (mul_le_of_le_one_left (by positivity) (show |B-d| ≤ 1 by
    rw [abs_le];constructor <;> linarith [a.1,a.2,b.1,b.2])).trans
  apply mul_le_of_le_one_right (sq_nonneg _)
  nlinarith [sq_abs (deriv F x), (j x).1,abs_nonneg (deriv F x)]

-- REPORTS
end SK
end
end
#check SK.heat_test_meas
#print axioms SK.heat_test_meas
#check SK.affine_down
#print axioms SK.affine_down
#check SK.clock_cell_bound
#print axioms SK.clock_cell_bound
