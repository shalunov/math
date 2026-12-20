module
public import SKFMovingTests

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


variable {U : ℕ → ℝ → ℝ} {Z : ℕ → ProbabilityMeasure ℝ} {η : ProbabilityMeasure ℝ}

theorem local_derivative (a : localLimit U F) (h : ∀ n, squareSmooth (U n)) :
    localLimit (fun n => deriv (U n)) (deriv F) := by
  intro k p x y t
  exact square_converge (F:=F) (x:=x) (s:=y) (fun n => h (k n))
    (fun z => a k p _ _ (t.add_const z))

theorem local_of_uniform (a : Continuous F)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x, |U n x - F x| < ε) :
    localLimit U F := by
  intro k p x y t
  rw [Metric.tendsto_nhds]
  intro ε v
  filter_upwards [p.eventually (h _ (half_pos v)),Metric.tendsto_nhds.mp
    ((a.tendsto y).comp t) _ (half_pos v)] with n hn hv
  apply (dist_triangle _ (F (x n)) _).trans_lt
  rw [Real.dist_eq]
  exact (add_lt_add (hn _) hv).trans_eq (add_halves _)

theorem square_mean_limit (q : Tendsto Z atTop (𝓝 η))
    (a : localLimit U F) (h : Continuous F) (m : ∀ n, Measurable (U n))
    (b : ∀ n x, |U n x| ≤ 1) (v : ∀ x, |F x| ≤ 1) :
    Tendsto (fun n => ∫ x, U n x ^ 2 ∂(Z n).toMeasure) atTop (𝓝 (∫ x, F x ^ 2 ∂η.toMeasure)) := by
  apply weak_moving q (fun k p x y t => (a k p x y t).pow 2) (by fun_prop) (by intro;fun_prop)
  · intro n x
    rw [abs_pow];exact pow_le_one₀ (abs_nonneg _) (b _ _)
  intro x
  rw [abs_pow];exact pow_le_one₀ (abs_nonneg _) (v _)

theorem smooth_continuous (h : squareSmooth F) : Continuous F :=
  continuous_iff_continuousAt.mpr fun x => (square_jet_deriv (h x)).continuousAt

variable [IsProbabilityMeasure α] {i : ℕ → ℕ}
theorem trailing_local (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (a : tracks i t) :
    localLimit (fun k => trailing Γ β X α k (i k)) (backwardHeat Γ β X α t) :=
  local_of_uniform (smooth_continuous (heat_square (backward_smooth hg hb X α t)))
    (fun _ => trailing_uniform hg hb X a)

theorem flow_local (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) {r : ℕ → ℝ}
    (a : Tendsto r atTop (𝓝 t)) :
    localLimit (fun k => backwardHeat Γ β X α (r k)) (backwardHeat Γ β X α t) :=
  local_of_uniform (smooth_continuous (heat_square (backward_smooth hg hb X α t)))
    (fun _ => moving_close (α:=α) (terminal_controlled hg hb X) (terminal_unit hg hb X 1) β a)

theorem squared_jets (q : Tendsto Z atTop (𝓝 η)) (a : localLimit U F)
    (m : ∀ n, heatSmooth (U n)) (b : ∀ n, squareSmooth (deriv (U n)))
    (h : heatSmooth F) (v : squareSmooth (deriv F)) :
    Tendsto (fun n => ∫ x, deriv (U n) x ^ 2 ∂(Z n).toMeasure) atTop
      (𝓝 (∫ x, deriv F x ^ 2 ∂η.toMeasure)) ∧
    Tendsto (fun n => ∫ x, deriv (deriv (U n)) x ^ 2 ∂(Z n).toMeasure) atTop
      (𝓝 (∫ x, deriv (deriv F) x ^ 2 ∂η.toMeasure)) := by
  have f := local_derivative a (fun n => heat_square (m n))
  have w : Continuous (deriv (deriv F)) := by
    apply continuous_iff_seqContinuous.mpr
    intro x y t
    exact square_converge (Y:=fun _ => deriv F) (F:=deriv F) (x:=x) (s:=y)
      (fun _ => v) (fun z => ((smooth_continuous v).tendsto _).comp (t.add_const z))
  exact ⟨square_mean_limit q f (smooth_continuous v) (fun _ => measurable_deriv _)
      (fun _ x => (m _ x).1) (fun x => (h x).1),
    square_mean_limit q (local_derivative f b) w (fun _ => measurable_deriv _)
      (fun n => jet_curvature (m n)) (jet_curvature h)⟩

-- REPORTS
end SK
end
end
#check SK.local_derivative
#print axioms SK.local_derivative
#check SK.local_of_uniform
#print axioms SK.local_of_uniform
#check SK.square_mean_limit
#print axioms SK.square_mean_limit
#check SK.smooth_continuous
#print axioms SK.smooth_continuous
#check SK.trailing_local
#print axioms SK.trailing_local
#check SK.flow_local
#print axioms SK.flow_local
#check SK.squared_jets
#print axioms SK.squared_jets
