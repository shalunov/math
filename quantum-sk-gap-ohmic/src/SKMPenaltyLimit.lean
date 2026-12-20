module
public import SKMGainPrice

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK


variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

variable {x : ReplicaTape} {p : ReplicaPanel m} {d q t L : ℝ}
variable {r : ℕ → ℝ}
variable {z : ↥Band} {hb : 0 < β}

variable {α : Measure ↥Band}

theorem unround_penalty [IsProbabilityMeasure α]
    (hp : ∀ᵐ z ∂α, 0 ≤ z.val) :
    Tendsto (fun k => ∫ z, z.val ^ 2 ∂α.map (rounded k)) atTop
      (𝓝 (∫ z, z.val ^ 2 ∂α)) := by
  have c : Continuous (fun z : ↥Band => z.val^2) := by fun_prop
  simp_rw [integral_map (mesh_meas _).aemeasurable c.aestronglyMeasurable]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun k => ((c.measurable.comp (mesh_meas k)).aestronglyMeasurable))
    (integrable_const _) (fun k => Eventually.of_forall fun z => ?_) ?_
  · rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr (rounded k z).property)
  filter_upwards [hp] with z hz
  have t : Tendsto (fun k => (rounded k z).val) atTop (𝓝 z.val) :=
    tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ => dist_nonneg)
      (fun i => by rw [dist_comm,Real.dist_eq]; exact (mesh_error i hz).2)
      tendsto_one_div_add_atTop_nhds_zero_nat
  exact t.pow 2

theorem numerator_price_limit (hg : 0 ≤ Γ) (hb : 0 < β)
    (s : SelectedArray Γ β γ X N v ρ)
    (a : AdmissibleTop hb D (overlapMarginal ρ) z)
    (g : ScalarValue Γ hb D X (overlapMarginal ρ) L) :
    Tendsto (numeratorSteps Γ β X (overlapMarginal ρ)) atTop
      (𝓝 (L - β^2/4 * secondMass ρ)) := by
  have p := unround_penalty (α:=overlapMarginal ρ)
    (by filter_upwards [Measure.support_mem_ae] with x h; exact (a.2.1 x h).1)
  apply ((price_mesh_limit hg hb s a g).sub (p.const_mul (β^2/4))).congr'
  filter_upwards with k
  rw [scalar_price, add_sub_cancel_right]

theorem sharp_alternative (hg : 0 ≤ Γ) (hb : 0 < β)
    (h : γ ∈ Set.Ioo (1/4:ℝ) (1/2))
    (d : D ∈ optimizerSet β (physicalF Γ β) 0) :
    let X := shiftedMark (β^2/4) 0 D
    matchedRowTest Γ β γ D ∨ ∃ N v ρ z g,
      SelectedArray Γ β γ X N v ρ ∧
      AdmissibleTop hb D (overlapMarginal ρ) z ∧ 0 < z.val ∧ 0 < secondMass ρ ∧
      Tendsto (numeratorSteps Γ β X (overlapMarginal ρ)) atTop (𝓝 g) ∧
      Tendsto (modelGain Γ β γ X N v) atTop (𝓝 (g + β^2/4 * secondMass ρ)) ∧
      Tendsto (scalarPrice Γ β X (overlapMarginal ρ)) atTop (𝓝 (g + β^2/4 * secondMass ρ)) ∧
      g + β^2/4 * secondMass ρ ≤ physicalF Γ β X ∧
      physicalF Γ β X ≤ ringFree Γ β X := by
  intro X
  rcases matched_alternative hg hb h d with u|⟨N,v,ρ,z,L,s,a,b,c,w,g,f,_⟩
  · exact .inl u
  refine .inr ⟨N,v,ρ,z,_,s,a,b,c,numerator_price_limit hg hb s a g,?_⟩
  rw [sub_add_cancel]
  exact ⟨w,price_mesh_limit hg hb s a g,f,contact_ring_upper hg hb X⟩

-- REPORTS
end SK
end
end
#check SK.unround_penalty
#print axioms SK.unround_penalty
#check SK.numerator_price_limit
#print axioms SK.numerator_price_limit
#check SK.sharp_alternative
#print axioms SK.sharp_alternative
