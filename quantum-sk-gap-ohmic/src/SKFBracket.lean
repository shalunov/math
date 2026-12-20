module
public import SKFClockIntegral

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


variable [IsProbabilityMeasure α] {hg : 0 ≤ Γ} {η : ℝ → ProbabilityMeasure ℝ}

theorem clock_rate_limit (a : actualForward hg hb X α η) (u : t ∈ Set.Ico (0:ℝ) 1) :
    Tendsto (fun k => discreteRate hg hb X α k (clockIndex k t)) atTop
      (𝓝 (clockRate β (backwardHeat Γ β X α) η t)) := by
  have v : t ∈ Set.Icc (0:ℝ) 1 := ⟨u.1,u.2.le⟩
  have y := (moving_tests a v (tracks_floor (r:=fun _ => t) (fun _ => v) tendsto_const_nhds)
    (tracks_right u)).2
  rw [Metric.tendsto_nhds]
  intro ε e
  filter_upwards [Metric.tendsto_nhds.mp y _ (half_pos e),
    bracket_error (α:=α) hg hb X (half_pos e)] with k h b
  apply (dist_triangle _ (bracketValue hg hb X α k (clockIndex k t) (clockIndex k t + 1)) _).trans_lt
  rw [Real.dist_eq]
  exact (add_lt_add_of_le_of_lt (b _ (inner_index k u)) h).trans_eq (add_halves _)

theorem rate_domination (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) :
    ∀ᶠ k in atTop, ∀ i < k+1, |discreteRate hg hb X α k i| ≤ 1+β^2 := by
  filter_upwards [bracket_error (α:=α) hg hb X one_pos] with k h i hi
  have v : |bracketValue hg hb X α k i (i+1)| ≤ β^2 := by
    rw [bracketValue,abs_mul,abs_of_nonneg (sq_nonneg _),←Real.norm_eq_abs]
    apply mul_le_of_le_one_right (sq_nonneg _)
    refine (norm_integral_le_of_norm_le_const (C:=1) (Eventually.of_forall fun x => ?_)).trans_eq (by simp)
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (jet_curvature
      (trailing_spatial (α:=α) hg hb X k (i+1)).smooth _)
  have m := (abs_add_le _ _).trans (add_le_add (h _ hi) v)
  rwa [sub_add_cancel] at m

theorem actual_bracket (a : actualForward hg hb X α η) (h : t ∈ Set.Icc (0:ℝ) 1) :
    momentAt (backwardHeat Γ β X α) η t =
      ∫ x in (0:ℝ)..t, clockRate β (backwardHeat Γ β X α) η x := by
  have e := stopped_limit (slopeGrid hg hb X α) _ (rate_domination hg hb X) (fun _ => clock_rate_limit a) h
  have v := tracks_floor (r:=fun _ => t) (fun _ => h) tendsto_const_nhds
  have u : tracks (fun _ => 0) 0 := ⟨fun _ => Nat.zero_le _,by simp [level]⟩
  have z := (moving_tests a (t:=0) ⟨le_rfl,zero_le_one⟩ u u).1
  have b : momentAt (backwardHeat Γ β X α) η 0 = 0 := by
    rw [momentAt,forward_initial a,integral_dirac,backward_unbiased hg hb];norm_num
  have j := (moving_tests a h v v).1.sub z
  rw [b,sub_zero] at j
  exact tendsto_nhds_unique j e

-- REPORTS
end SK
end
end
#check SK.clock_rate_limit
#print axioms SK.clock_rate_limit
#check SK.rate_domination
#print axioms SK.rate_domination
#check SK.actual_bracket
#print axioms SK.actual_bracket
