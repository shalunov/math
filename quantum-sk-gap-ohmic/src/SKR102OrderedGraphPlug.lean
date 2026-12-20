module
public import SKRight17

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

theorem r102_grid_K_mono {J L : Kern} (h : ∀ᵐ u ∂clock2, L u ≤ J u)
    (k : ℕ) (i : Fin (k+1) × Fin (k+1)) :
    r102GridK L k i ≤ r102GridK J k i := by
  unfold r102GridK
  apply integral_mono_ae
  · exact ((Lp.memLp L).integrable (by norm_num)).integrableOn
  · exact ((Lp.memLp J).integrable (by norm_num)).integrableOn
  · exact ae_mono Measure.restrict_le_self h

theorem r102_ising_coupling_mono {Γ : ℝ} {J L : Kern} (h : ∀ᵐ u ∂clock2, L u ≤ J u)
    {k : ℕ} (E : R102Backbone k) (e : R102BondLabels E) :
    r102IsingCoupling Γ L E e ≤ r102IsingCoupling Γ J E e := by
  cases e with
  | inl e => exact le_rfl
  | inr e => exact r102_grid_K_mono h k e

end SK
end
end
