module
public import SKTPriceDerivative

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


def carried (F : ℝ → ℝ) (s : ℝ) : ℕ → (ℕ → ℝ) → ℕ → ℝ → ℝ :=
  Nat.rec (motive:=fun _ => (ℕ → ℝ) → ℕ → ℝ → ℝ) (fun _ _ _ => 0) fun l child w i x =>
    let G := heatTower (shiftSeq w) (fun _ => s) l F
    match i with
    | 0 => deriv G x ^ 2
    | i+1 => ∫ y, child (shiftSeq w) i (x+s*y) ∂heatDraw G (w 0) s x

theorem carried_unit (h : controlledLog C F) (j : unitSlope F) (a : heatSmooth F)
    (b : ∀ i, w i ∈ Set.Icc (0:ℝ) 1) (s : ℝ) (l i : ℕ) :
    Measurable (carried F s l w i) ∧ ∀ x, carried F s l w i x ∈ Set.Icc (0:ℝ) 1 := by
  induction l generalizing w i with
  | zero => simp [carried]
  | succ l ih =>
    have m (i) : shiftSeq w i ∈ Set.Icc (0:ℝ) 1 := b (i+1)
    obtain ⟨_,e⟩ := heat_tree_control l (fun _ => s) h (fun i => (m i).1)
    have v := tower_smooth h j a m (fun _ => s) l
    cases i with
    | zero =>
      refine ⟨(measurable_deriv _).pow_const _,fun x => ⟨sq_nonneg _,?_⟩⟩
      have y := pow_le_one₀ (abs_nonneg _) (v x).1 (n:=2)
      rw [sq_abs] at y
      exact y
    | succ i =>
      obtain ⟨z,r⟩ := ih m i
      refine ⟨heat_test_meas e z (b 0).1 s,fun x => ?_⟩
      have := heat_draw_prob e (w 0) s x
      change (∫ y, carried F s l (shiftSeq w) i (x+s*y) ∂heatDraw (heatTower (shiftSeq w) (fun _ => s) l F) (w 0) s x) ∈ _
      exact ⟨integral_nonneg (fun _ => (r _).1),
        (integral_mono_of_nonneg (Eventually.of_forall fun _ => (r _).1) (integrable_const (1:ℝ))
          (Eventually.of_forall fun _ => (r _).2)).trans_eq (by simp)⟩

-- REPORTS
end SK
end
end
#check SK.carried_unit
#print axioms SK.carried_unit
