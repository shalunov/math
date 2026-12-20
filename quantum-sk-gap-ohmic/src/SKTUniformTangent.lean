module
public import SKTClockPrice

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

theorem small_mesh (hb : 0 < β) (v : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ᶠ k : ℕ in atTop, ∀ t ∈ Set.Ioc (0:ℝ) δ,
    ∃ r : ℝ, shortStep (β / Real.sqrt ((k:ℝ)+1)) t r (clockLimitBound β) ∧
      β^2 * flowLoss (clockLimitBound β) * r / 2 ≤ ε := by
  let B := clockLimitBound β
  have y : 0 < B := add_pos_of_pos_of_nonneg (sq_pos_of_pos hb) (cell_budget_nonneg β)
  have m : 0 < β^2 * flowLoss B := mul_pos (sq_pos_of_pos hb)
    (by unfold flowLoss; positivity)
  let δ := min (1/2) (min (1/(6*B)) (ε/(β^2 * flowLoss B)))
  have p : 0 < δ := by unfold δ;positivity
  have h : δ ≤ 1/2 := min_le_left .. 
  have i : δ ≤ 1/(6*B) := (min_le_right ..).trans (min_le_left ..)
  have j : δ ≤ ε/(β^2 * flowLoss B) := (min_le_right ..).trans (min_le_right ..)
  refine ⟨δ,p,by linarith,?_⟩
  filter_upwards [cell_asymptotic (fun k => by positivity) (cell_vanish β) p] with k a
  intro t ht
  refine ⟨δ,⟨ht.1.le,ht.2.trans h,ht.2,by linarith,?_,?_,a⟩,?_⟩
  · apply le_trans _ (le_add_of_nonneg_right (cell_budget_nonneg β))
    exact (le_mul_of_one_le_left (sq_nonneg _) (show 1 ≤ (↑(k+1:ℕ):ℝ) by simp)).trans_eq
      (variance_grid β k)
  · rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 6*B)).mp (ht.2.trans i)
  rw [mul_comm (β^2 * flowLoss _)]
  linarith only [(le_div_iff₀ m).mp j,v]

theorem uniform_tangent [IsProbabilityMeasure α] (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern)
    (u : ↥Band) (v : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ᶠ k in atTop, ∀ t ∈ Set.Ioc (0:ℝ) δ,
      |(meshLine Γ β X α u k t - meshLine Γ β X α u k 0)/t - meshClock Γ β X α u k| ≤ ε := by
  obtain ⟨δ,p,j,o⟩ := small_mesh hb v
  refine ⟨δ,p,j,?_⟩
  filter_upwards [o] with k hk
  intro t ht
  obtain ⟨r,h,e⟩ := hk t ht
  exact (price_tangent hg hb X u k ht.1 h).trans e

-- REPORTS
end SK
end
end
#check SK.small_mesh
#print axioms SK.small_mesh
#check SK.uniform_tangent
#print axioms SK.uniform_tangent
