module
public import SKTDerivative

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


theorem tower_smooth (h : controlledLog C F) (j : unitSlope F) (a : heatSmooth F)
    (p : ∀ i, w i ∈ Set.Icc (0:ℝ) 1) (r : ℕ → ℝ) (l : ℕ) :
    heatSmooth (heatTower w r l F) := by
  induction l generalizing F C with
  | zero => exact a
  | succ l ih =>
    exact ih (heat_step_bound h (r l) (p l).1)
      (heat_unit h j (p l).1 _) (heat_draw_smooth h j a (p l) _)

theorem continuum_smooth (h : controlledLog C F) (j : unitSlope F) (a : heatSmooth F)
    (β : ℝ) (α : Measure ↥Band) [IsProbabilityMeasure α] :
    heatSmooth (continuumHeat β α F) :=
  jet_closed (fun k => tower_smooth (w:=slabMass α k) h j a
    (fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩) (treeSite β k) (k+1))
    (continuum_limit h j β α)

theorem backward_smooth (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern)
    (α : Measure ↥Band) [IsProbabilityMeasure α] (t : ℝ) :
    heatSmooth (backwardHeat Γ β X α t) :=
  continuum_smooth (terminal_controlled hg hb X) (terminal_unit hg hb X 1)
    (terminal_smooth hg hb X 1) _ _

theorem backward_curvature (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern)
    (α : Measure ↥Band) [IsProbabilityMeasure α] (t x : ℝ) :
    |deriv (deriv (backwardHeat Γ β X α t)) x| ≤ 1 :=
  jet_curvature (backward_smooth hg hb X α t) x

theorem jet_compare (a : heatSmooth F) (g : heatSmooth G)
    (e : ∀ x, F x ≤ G x ∧ G x ≤ F x + B) (x : ℝ) (v : |t| ≤ 1) :
    (deriv G x - deriv F x)*t ≤ B + jetError t ∧
    (deriv F x - deriv G x)*t ≤ B + jetError t := by
  have h := jet_secant (a x) v
  have j := jet_secant (g x) v
  constructor <;> linarith [e x,e (x+t)]

theorem backward_uniform_derivative (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern)
    (t : ℝ) {ε : ℝ} (v : 0 < ε) :
    ∀ᶠ k in atTop, ∀ (α : Measure ↥Band) [IsProbabilityMeasure α], ∀ x,
      |deriv (heatTower (slabMass (rescaledLaw t α) k)
        (treeSite (flowScale β t) k) (k+1) (terminalLog Γ β X 1)) x -
        deriv (backwardHeat Γ β X α t) x| < ε := by
  let u := min 1 (ε/4)
  have p : 0 < u := lt_min one_pos (by positivity)
  have l : u ≤ 1 := min_le_left .. 
  have c : u ≤ ε/4 := min_le_right ..
  have j : jetError u < ε*u/2 := by
    rw [jetError,abs_of_pos p]
    nlinarith [mul_le_mul_of_nonneg_left l (sq_nonneg u),
      mul_le_mul_of_nonneg_right c p.le,mul_pos v p]
  filter_upwards [(modulus_vanish (flowScale β t)).eventually
    (gt_mem_nhds (by positivity : 0 < ε*u/2))] with k hk α i x
  have a := terminal_controlled hg hb X
  have b := terminal_unit hg hb X 1
  have m := tower_smooth (w:=slabMass (rescaledLaw t α) k) a b (terminal_smooth hg hb X 1)
    (fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩) (treeSite (flowScale β t) k) (k+1)
  have q := jet_compare (backward_smooth hg hb X α t) m
    (fun y => continuum_bounds a b _ _ y k) x (t:=u) (by rwa [abs_of_pos p])
  rw [abs_lt]
  constructor
  · apply lt_of_mul_lt_mul_right _ p.le
    linarith only [q.2,hk,j]
  apply lt_of_mul_lt_mul_right _ p.le
  linarith only [q.1,hk,j]

-- REPORTS
end SK
end
end
#check SK.tower_smooth
#print axioms SK.tower_smooth
#check SK.continuum_smooth
#print axioms SK.continuum_smooth
#check SK.backward_smooth
#print axioms SK.backward_smooth
#check SK.backward_curvature
#print axioms SK.backward_curvature
#check SK.jet_compare
#print axioms SK.jet_compare
#check SK.backward_uniform_derivative
#print axioms SK.backward_uniform_derivative
