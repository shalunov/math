module
public import SKTTangentTower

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


variable {σ ε R K L Y J : ℝ}

variable {W : massPath}

theorem tower_tangent (o : shortStep s t ε B)
    (h : controlledLog C F) (j : unitSlope F) (a : heatSmooth F) (b : affineMass W)
    (l : ℕ) (c : (l:ℝ)*cellBudget s ≤ B) (x : ℝ) (p : 0<t) :
    |(heatTower (W t) (fun _ => s) l F x-heatTower (W 0) (fun _ => s) l F x)/t -
      clockTower F s l W x| ≤ (l:ℝ)*s^2*flowLoss B*ε/2 := by
  have pos := (Real.add_one_le_exp _).trans (signed_tower o (Or.inl rfl) h j a b l c x)
  have neg := (Real.add_one_le_exp _).trans (signed_tower o (Or.inr rfl) h j a b l c x)
  rw [← show ∀ a b : ℝ, (a-b*t)/t=a/t-b from fun a b => by rw [sub_div,mul_div_cancel_right₀ _ p.ne'],abs_div,abs_of_pos p,div_le_iff₀ p,abs_le]
  constructor <;> linarith

def meshClock (Γ β : ℝ) (X : Kern) (α : Measure ↥Band) (u : ↥Band) (k : ℕ) :=
  clockTower (terminalLog Γ β X 1) (β / Real.sqrt ((k:ℝ)+1)) (k+1) (moveSlabs α u k) 0

def clockLimitBound (β : ℝ) := β^2 + cellBudget β

theorem variance_grid (β : ℝ) (k : ℕ) :
    (↑(k+1:ℕ):ℝ)*(β / Real.sqrt ((k:ℝ)+1))^2 = β^2 := by
  rw [div_pow,Real.sq_sqrt (by positivity)]
  push_cast;field_simp

theorem mesh_clock_limit_bound [IsProbabilityMeasure α] (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern)
    (u : ↥Band) (k : ℕ) : |meshClock Γ β X α u k| ≤ β^2 :=
  ((clock_tame (terminal_controlled hg hb X) (terminal_unit hg hb X 1)
    (terminal_smooth hg hb X 1) (mass_rails u k) _ (k+1)).2 0).trans_eq (variance_grid β k)

theorem price_tangent [IsProbabilityMeasure α] (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern)
    (u : ↥Band) (k : ℕ) (p : 0<t)
    (o : shortStep (β / Real.sqrt ((k:ℝ)+1)) t ε (clockLimitBound β)) :
    |(meshLine Γ β X α u k t - meshLine Γ β X α u k 0)/t - meshClock Γ β X α u k| ≤
      β^2 * flowLoss (clockLimitBound β) * ε / 2 := by
  have l := tower_tangent o (terminal_controlled hg hb X) (terminal_unit hg hb X 1)
    (terminal_smooth hg hb X 1) (mass_rails (α:=α) u k) (k+1)
    ((mesh_budget_uniform β k).trans (le_add_of_nonneg_left (sq_nonneg β))) 0 p
  rw [variance_grid] at l
  exact l

-- REPORTS
end SK
end
end
#check SK.tower_tangent
#print axioms SK.tower_tangent
#check SK.variance_grid
#print axioms SK.variance_grid
#check SK.mesh_clock_limit_bound
#print axioms SK.mesh_clock_limit_bound
#check SK.price_tangent
#print axioms SK.price_tangent
