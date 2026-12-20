module
public import SKCloneOriginalFiniteTestedPrice

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace SK

/-- The volume limit is taken first. The discrete compensation,
zero-test pressure and actual bounded read may converge along a
separate mesh: choose one mesh before sending volume to infinity.
A null original constraint stays outside the positive-prior log. -/
theorem clone_group_n_first_limit_wall {P Z B E L ω : ℕ→ℝ} {A b e θ c : ℝ}
    {PositivePrior : ℕ→Prop}
    (hZ : Tendsto Z atTop (𝓝 A)) (hB : Tendsto B atTop (𝓝 b))
    (hE : Tendsto E atTop (𝓝 e)) (hω : Tendsto ω atTop (𝓝 0))
    (hFinite : ∀ k,∀ᶠ n in atTop,PositivePrior n→
      P n≤Z k+θ*B k+c+E k+L k*ω n) (δ : ℝ) (hδ : 0<δ) :
    ∀ᶠ n in atTop, PositivePrior n→P n≤A+θ*b+c+e+δ := by
  have h := ((hZ.add (hB.const_mul θ)).add_const c).add hE
  have hp : A+θ*b+c+e < A+θ*b+c+e+δ/2 := lt_add_of_pos_right _ (half_pos hδ)
  obtain ⟨k,hk⟩ := (h.eventually_lt_const hp).exists
  have hn := hω.const_mul (L k)
  rw [mul_zero] at hn
  filter_upwards [hFinite k,hn.eventually_lt_const (half_pos hδ)] with n hF hn hPos
  exact (hF hPos).trans (by linarith only [hk,hn])

end SK
end
end
#print axioms SK.clone_group_n_first_limit_wall
