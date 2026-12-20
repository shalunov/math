module
public import SKTContinuumTangent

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


variable {W : massPath} {ε : ℝ}

theorem mesh_response_converges [IsProbabilityMeasure α] (hg : 0 ≤ Γ) (hb : 0 < β)
    (X : Kern) (u : ↥Band) :
    Tendsto (meshResponse Γ β X α u) atTop (𝓝 (priceRate Γ β X α u)) := by
  rw [Metric.tendsto_nhds]
  intro ε h
  obtain ⟨δ,p,_,o⟩ := uniform_tangent (α:=α) hg hb X u (half_pos h)
  filter_upwards [o,Metric.tendsto_nhds.mp (mesh_clock_converges (α:=α) hg hb X u)
    _ (half_pos h)] with k hk v
  have l := segment_slope_iff.mp (mesh_first_variation (α:=α) hg hb X u k)
  have i : |meshResponse Γ β X α u k - meshClock Γ β X α u k| ≤ ε/2 := by
    apply le_of_tendsto (l.sub_const (meshClock Γ β X α u k)).abs
    filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds p)] with t a b
    exact hk t ⟨a,b.le⟩
  rw [Real.dist_eq] at v ⊢
  rw [abs_lt] at v ⊢
  rw [abs_le] at i
  constructor <;> linarith

variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

theorem price_rate_lower (hg : 0 ≤ Γ) (hb : 0 < β)
    (e : γ < 1/2) (d : D ∈ optimizerSet β (physicalF Γ β) 0)
    (s : SelectedArray Γ β γ (shiftedMark (β^2/4) 0 D) N v ρ)
    (a : AdmissibleTop hb D (overlapMarginal ρ) z) (u : ↥Band) (v : 0 ≤ u.val) :
    β^2/4*(secondMass ρ - u.val^2) ≤
      priceRate Γ β (shiftedMark (β^2/4) 0 D) (overlapMarginal ρ) u := by
  apply ge_of_tendsto (segment_slope_iff.mp (continuum_first_variation hg hb _ _))
  filter_upwards [positive_small] with t ht
  have j : t ∈ Set.Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2⟩
  have w := segment_min hg hb e d s a u v j
  simp only [Set.mem_ofPred_eq, continuumPrice, move_start, move_square u j] at w
  unfold priceLine secondMass
  rw [move_start,le_div_iff₀ ht.1]
  linarith only [w]

-- REPORTS
end SK
end
end
#check SK.mesh_response_converges
#print axioms SK.mesh_response_converges
#check SK.price_rate_lower
#print axioms SK.price_rate_lower
