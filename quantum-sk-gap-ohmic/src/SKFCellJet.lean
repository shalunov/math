module
public import SKFScore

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


theorem transport_diff (h : controlledLog C F) (l : unitSlope F) (a : heatSmooth F)
    (p : d ∈ Set.Icc (0:ℝ) 1) (j : Differentiable ℝ G)
    (g : Tame G) (q : ∀ y, |weightedDiff F d G y| ≤ B) (s : ℝ) :
    Differentiable ℝ (transportCell F d s G) ∧
    weightedDiff (massStep d s F) d (transportCell F d s G) =
      transportCell F d s (weightedDiff F d G) := by
  have y := scored_slope h l a p j g q s
  have m := heat_draw_smooth h l a p s
  have z : Differentiable ℝ (transportCell F d s G) := by
    intro x
    have v := (y x).div (((jet_slope (m x)).const_mul d).exp) (Real.exp_pos _).ne'
    have e : (scored (massStep d s F) d (transportCell F d s G) /
        fun x => Real.exp (d*massStep d s F x)) = transportCell F d s G := by
      funext u
      exact mul_div_cancel_left₀ _ (Real.exp_pos _).ne'
    rw [← e]
    exact v.differentiableAt
  refine ⟨z,funext fun x => ?_⟩
  exact mul_left_cancel₀ (Real.exp_pos (d * massStep d s F x)).ne'
    ((weighted_at m z d x).unique (y x))

theorem slope_adjusted (F : ℝ → ℝ) (d : ℝ) : weightedDiff F d (deriv F) = adjusted F d := by
  funext x; unfold weightedDiff adjusted; ring

theorem carry_curvature (h : controlledLog C F) (l : unitSlope F) (a : Spatial F d)
    (p : d ∈ Set.Icc (0:ℝ) 1) (s : ℝ) :
    Differentiable ℝ (deriv (massStep d s F)) ∧
    adjusted (massStep d s F) d = transportCell F d s (adjusted F d) := by
  have e : transportCell F d s (deriv F) = deriv (massStep d s F) :=
    funext fun x => (heat_draw_mean h l a.smooth p s x).deriv.symm
  have v := transport_diff h l a.smooth p a.twice
    ⟨measurable_deriv _,1,fun x => (a.smooth x).1⟩
    (B:=2) (by rw [slope_adjusted];exact adj_bound a.smooth p) s
  rwa [e,slope_adjusted,slope_adjusted] at v

theorem spatial_step (h : controlledLog C F) (l : unitSlope F) (a : Spatial F d)
    (p : d ∈ Set.Icc (0:ℝ) 1) (s : ℝ) : Spatial (massStep d s F) d := by
  obtain ⟨j,e⟩ := carry_curvature h l a p s
  obtain ⟨u,v⟩ := transport_diff h l a.smooth p a.three
    ⟨a.three.continuous.measurable,2,adj_bound a.smooth p⟩ a.bound s
  refine ⟨heat_draw_smooth h l a.smooth p s,j,e.symm ▸ u,fun x => ?_⟩
  change |weightedDiff (massStep d s F) d (adjusted (massStep d s F) d) x| ≤ _
  rw [e,v,transportCell,←Real.norm_eq_abs]
  have := heat_draw_prob h d s x
  exact (norm_integral_le_of_norm_le_const (C:=1+6*(1-d))
    (Eventually.of_forall fun z => (Real.norm_eq_abs _).trans_le (a.bound (x+s*z)))).trans_eq (by simp)

-- REPORTS
end SK
end
end
#check SK.transport_diff
#print axioms SK.transport_diff
#check SK.slope_adjusted
#print axioms SK.slope_adjusted
#check SK.carry_curvature
#print axioms SK.carry_curvature
#check SK.spatial_step
#print axioms SK.spatial_step
