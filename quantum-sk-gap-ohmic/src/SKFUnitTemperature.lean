module
public import SKFTopBarrier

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


variable {N : ℕ → ℕ} {u : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

theorem top_barrier (hg : 0 ≤ Γ) (hb : 0 < β) (e : γ < 1/2)
    (d : D ∈ optimizerSet β (physicalF Γ β) 0)
    (s : SelectedArray Γ β γ (shiftedMark (β^2/4) 0 D) N u ρ)
    (p : AdmissibleTop hb D (overlapMarginal ρ) z) :
    Real.exp (-(β^2*z.val)) ≤ 1 - z.val ∧ Real.exp (-(β^2)) < 1 - z.val := by
  obtain ⟨η,a⟩ := construct_forward hg hb (shiftedMark (β^2/4) 0 D) (overlapMarginal ρ)
  exact selected_top_margin a p (selected_minimum hg hb e d s).1.le

theorem unit_temperature_zero (hg : 0 ≤ Γ) (hb : 0 < β) (e : γ < 1/2)
    (d : D ∈ optimizerSet β (physicalF Γ β) 0)
    (s : SelectedArray Γ β γ (shiftedMark (β^2/4) 0 D) N u ρ)
    (p : AdmissibleTop hb D (overlapMarginal ρ) z) (b : β ≤ 1) :
    z.val = 0 := by
  have m := (p.2.1 z p.1).1
  by_contra j
  have l := Real.add_one_lt_exp (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hb.ne') j))
  have h := mul_le_of_le_one_left m (show β^2 ≤ 1 from pow_le_one₀ hb.le b)
  linarith [(top_barrier hg hb e d s p).1]

theorem matched_unit_temperature (hg : 0 ≤ Γ) (hb : 0 < β)
    (e : γ ∈ Set.Ioo (1/4:ℝ) (1/2)) (d : D ∈ optimizerSet β (physicalF Γ β) 0)
    (b : β ≤ 1) :
    matchedRowTest Γ β γ D ∧ ringState Γ β 1 D ∧
    ∀ N v ρ, SelectedArray Γ β γ (shiftedMark (β^2/4) 0 D) N v ρ →
      ∀ u : ℝ, 0 < u → Tendsto (fun i => (powerLaw (N i)).real
        (excludedDraws Γ β γ (shiftedMark (β^2/4) 0 D) (N i) u (v i))) atTop (𝓝 0) := by
  have f {N v ρ} (s : SelectedArray Γ β γ (shiftedMark (β^2/4) 0 D) N v ρ) :
      matchedRowTest Γ β γ D ∧ ∀ u : ℝ, 0 < u → Tendsto (fun i => (powerLaw (N i)).real
        (excludedDraws Γ β γ (shiftedMark (β^2/4) 0 D) (N i) u (v i))) atTop (𝓝 0) := by
    obtain ⟨z,p⟩ := hierarchy_endpoint hg hb e.2 d s
    exact top_row_limit hg hb e.2 d s p (unit_temperature_zero hg hb e.2 d s p b)
  obtain ⟨_,_,_,s⟩ := selected_array hg hb e d
  exact ⟨(f s).1,(selected_state hg hb e d (f s).1).2,fun _ _ _ w => (f w).2⟩

theorem grid_profile_floor (hg : 0 ≤ Γ) {w : GridSpace β} (h : GridGood Γ hb w)
    (t : ℝ) (v : t ∈ Set.Icc 0 β) : 1 - Γ*β ≤ profile Γ hb w t := by
  have k : profile Γ hb w 0 = 1 := (profile_tick hg h (origin hb)).trans (h.diag _)
  have f (u : ℝ) (hu : 0 ≤ u) (p : u ≤ β/2) : 1 - Γ*β ≤ profile Γ hb w u := by
    have j := profile_lip hg hb w u 0
    rw [k,sub_zero,abs_of_nonneg hu] at j
    nlinarith [(abs_le.mp j).1]
  rcases le_total t (β/2) with l|l
  · exact f t v.1 l
  rw [← profile_symm hg h v]
  exact f _ (sub_nonneg.mpr v.2) (by linarith)

-- REPORTS
end SK
end
end
#check SK.top_barrier
#print axioms SK.top_barrier
#check SK.unit_temperature_zero
#print axioms SK.unit_temperature_zero
#check SK.matched_unit_temperature
#print axioms SK.matched_unit_temperature
#check SK.grid_profile_floor
#print axioms SK.grid_profile_floor
