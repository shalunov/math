module
public import SKTSecant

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


theorem mesh_line_limit [IsProbabilityMeasure α] (hg : 0 ≤ Γ) (hb : 0 < β)
    (X : Kern) (u : ↥Band) (h : t ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun k => meshLine Γ β X α u k t) atTop
      (𝓝 (continuumNum Γ β X (pointMove α u t))) := by
  have := move_prob (α:=α) u h
  exact numerator_continuum hg hb X _

theorem right_rate_transfer [IsProbabilityMeasure α] (hg : 0 ≤ Γ) (hb : 0 < β)
    (X : Kern) (u : ↥Band)
    (r : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k in atTop,
      ∀ x ∈ Set.Ico (0:ℝ) δ, |lineRate Γ β X α u k x - d| ≤ ε) :
    HasDerivWithinAt (fun t => continuumNum Γ β X (pointMove α u t)) d (Set.Icc (0:ℝ) 1) 0 := by
  rw [segment_slope_iff, Metric.tendsto_nhds]
  intro ε h
  obtain ⟨δ,p,j⟩ := r (ε/2) (by positivity)
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds p),
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with t ht q y
  change 0 < t at ht
  have l := (((mesh_line_limit (α:=α) hg hb X u (t:=t) ⟨ht.le,by linarith⟩).sub
    (mesh_line_limit (α:=α) hg hb X u (t:=0) ⟨le_rfl, zero_le_one⟩)).div_const t).sub_const d
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (le_of_tendsto l.abs (j.mono fun k v =>
    rate_compare hg hb X u k ht y.le (fun x hx => v x ⟨hx.1,hx.2.trans q⟩))) (by linarith)

def clockPair (β : ℝ) (α : Measure ↥Band) (S : ℝ → ℝ) (u : ↥Band) :=
  β^2/2 * ∫ t, ((if u.val ≤ t then 1 else 0) - lawMass α t) * S t ∂clock

theorem transport_from_reads [IsProbabilityMeasure α] (hg : 0 ≤ Γ) (hb : 0 < β)
    (X : Kern) {S : ℝ → ℝ}
    (r : ∀ u : ↥Band, 0 ≤ u.val → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k in atTop,
      ∀ x ∈ Set.Ico (0:ℝ) δ, |lineRate Γ β X α u k x - clockPair β α S u| ≤ ε) :
    TransportVariation Γ β X α S := by
  intro u hu
  exact ⟨_, fun _ h => mesh_line_limit hg hb X u h, right_rate_transfer hg hb X u (r u hu)⟩

-- REPORTS
end SK
end
end
#check SK.mesh_line_limit
#print axioms SK.mesh_line_limit
#check SK.right_rate_transfer
#print axioms SK.right_rate_transfer
#check SK.transport_from_reads
#print axioms SK.transport_from_reads
