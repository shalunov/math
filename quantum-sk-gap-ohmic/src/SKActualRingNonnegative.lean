module
public import SKR102RingPeriodicEndpoint
public import SKR102RingZeroBias

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal Classical

namespace SK.ActualTerminal

/-- Nonnegativity of the actual zero-bias one-site circle covariance
from the original finite graph and continuum passage, including both
representations of the circle cut. -/
theorem actual_ring_cov_nonnegative {Γ β : ℝ} (hΓ : 0<Γ) (hβ : 0<β)
    (K : Kern) (hK : ∀ᵐ u ∂clock2,0≤K u)
    {x z : ℝ} (hx : x∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    0≤r102RingCov Γ β K (x,z) := by
  have inner (s t : ℝ) (hs : s∈Ioc (0:ℝ) 1) (ht : t∈Ioc (0:ℝ) 1) :
      0≤r102RingCov Γ β K (s,t) := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds
      (r102_mesh_cov_limit hΓ.le hβ K (Ioc_subset_Icc_self hs) (Ioc_subset_Icc_self ht))
      (Eventually.of_forall fun k=>?_ )
    obtain ⟨u,l,hh⟩ := r102_sorted_grid_nonempty k
    obtain ⟨i,hi⟩ := r102_grid_cell_exists k hs
    obtain ⟨j,hj⟩ := r102_grid_cell_exists k ht
    have hu : u∈r102GridPinSet k := r102_sort_grid_mem k (by rw [hh];exact List.mem_cons_self)
    have hl : ∀ b∈l,b∈r102GridPinSet k := fun b hm=>r102_sort_grid_mem k
      (by rw [hh];exact List.mem_cons_of_mem u hm)
    have ho : (u::l).Pairwise (·<·) := by rw [← hh];exact r102_sorted_grid_strict k
    have he := r102_backbone_duration_pos hβ k hu hu hl ho
    change 0≤r102MeshCov Γ β K k (s,t)
    rw [r102_actual_ising_zero_bias hΓ hβ K k hh hi hj]
    exact r102_finite_G_nonnegative hΓ hK _ he i j
  by_cases ex : x=0
  · subst x
    rw [r102_ring_cov_wrap_left hΓ.le hβ K z]
    by_cases ez : z=0
    · subst z
      rw [r102_ring_cov_wrap_right hΓ.le hβ K 1]
      exact inner 1 1 ⟨zero_lt_one,le_rfl⟩ ⟨zero_lt_one,le_rfl⟩
    · exact inner 1 z ⟨zero_lt_one,le_rfl⟩ ⟨lt_of_le_of_ne hz.1 (Ne.symm ez),hz.2⟩
  · by_cases ez : z=0
    · subst z
      rw [r102_ring_cov_wrap_right hΓ.le hβ K x]
      exact inner x 1 ⟨lt_of_le_of_ne hx.1 (Ne.symm ex),hx.2⟩ ⟨zero_lt_one,le_rfl⟩
    · exact inner x z ⟨lt_of_le_of_ne hx.1 (Ne.symm ex),hx.2⟩
        ⟨lt_of_le_of_ne hz.1 (Ne.symm ez),hz.2⟩

end SK.ActualTerminal
end
end
#print axioms SK.ActualTerminal.actual_ring_cov_nonnegative
