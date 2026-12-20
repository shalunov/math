module
public import SKTestedMarkov

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

theorem excluded_limit (hg : 0 ≤ Γ) (hb : 0 < β) (h : γ < 1/2)
    (d : D ∈ optimizerSet β (physicalF Γ β) 0)
    (s : SelectedArray Γ β γ (shiftedMark (β^2/4) 0 D) N v ρ)
    (z : secondMass ρ = 0) (u : ℝ) (hu : 0 < u) :
    Tendsto (fun i => (powerLaw (N i)).real
      (excludedDraws Γ β γ (shiftedMark (β^2/4) 0 D) (N i) u (v i))) atTop (𝓝 0) := by
  obtain ⟨c,_,p⟩ := excluded_square hg hb h d hu
  have l := ((volume_exp_zero one_pos 4).comp s.matched.1.1).add
    ((selected_square hg hb s).div_const c)
  simp only [Function.comp_def,mul_one,z,zero_div,add_zero] at l
  refine squeeze_zero' (Eventually.of_forall fun i => measureReal_nonneg) ?_ l
  filter_upwards [s.matched.1.1.eventually p] with i t
  exact t _ (s.matched.1.2.1 i).2.1

theorem array_row_test (hg : 0 ≤ Γ) (hb : 0 < β) (h : γ < 1/2)
    (d : D ∈ optimizerSet β (physicalF Γ β) 0)
    (s : SelectedArray Γ β γ (shiftedMark (β^2/4) 0 D) N v ρ)
    (z : secondMass ρ = 0) : matchedRowTest Γ β γ D := by
  intro u hu b p
  exact ⟨N,v,s.matched,((excluded_limit hg hb h d s z u hu).eventually (ge_mem_nhds p)).frequently⟩

theorem selected_obstacle (hg : 0 ≤ Γ) (hb : 0 < β) (h : γ ∈ Set.Ioo (1/4:ℝ) (1/2))
    (d : D ∈ optimizerSet β (physicalF Γ β) 0) (f : ¬ matchedRowTest Γ β γ D) :
    ∃ N v ρ, SelectedArray Γ β γ (shiftedMark (β^2/4) 0 D) N v ρ ∧
      0 < secondMass ρ ∧ ∀ (m : ℕ) (e : Fin m),
        (m:ℝ≥0∞) • linkedLaw ρ m e m =
        (panelLaw ρ m).prod (overlapMarginal ρ) + ∑ i ∈ Finset.univ.erase e, linkedLaw ρ m e i := by
  obtain ⟨N,v,ρ,s⟩ := selected_array hg hb h d
  refine ⟨N,v,ρ,s,lt_of_le_of_ne (integral_nonneg fun _ => sq_nonneg _) ?_,
    fun _ e => predictive_law hg hb s e⟩
  exact fun w => f (array_row_test hg hb h.2 d s w.symm)

-- REPORTS
end SK
end
end
#check SK.excluded_limit
#print axioms SK.excluded_limit
#check SK.array_row_test
#print axioms SK.array_row_test
#check SK.selected_obstacle
#print axioms SK.selected_obstacle
