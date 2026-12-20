module
public import SKCompactAtoms

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ}

theorem tube_kernel {t ε : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) (he : 0 < ε) :
    ∀ᶠ u in 𝓝 t, ∀ x, ‖testK u x-testK t x‖ < ε := by
  let s : Set (ℝ × CompactX) := {p | ‖testK p.1 p.2-testK t p.2‖ < ε}
  have l : ({t} : Set ℝ) ×ˢ (Set.univ : Set CompactX) ⊆ interior s := by
    rintro ⟨u,x⟩ ⟨rfl : u = t,_⟩
    apply mem_interior_iff_mem_nhds.mpr
    have h := ((testK_joint ht x).sub
      ((testK_cont (Set.Ioo_subset_Icc_self ht)).comp continuous_snd).continuousAt).norm
    exact h.preimage_mem_nhds (gt_mem_nhds (by simpa using he))
  obtain ⟨U,V,o,_,a,b,c⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ isOpen_interior l
  filter_upwards [o.mem_nhds (a (Set.mem_singleton _))] with u hu
  exact fun x => interior_subset (s := s) (c (show (u,x) ∈ U ×ˢ V from ⟨hu,b (Set.mem_univ x)⟩))

theorem moving_kernel {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) {u : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 t)) {ν : ℕ → ProbabilityMeasure CompactX}
    {ρ : ProbabilityMeasure CompactX} (hl : Tendsto ν atTop (𝓝 ρ)) :
    Tendsto (fun k => ∫ x, testK (u k) x ∂(ν k : Measure _)) atTop
      (𝓝 (∫ x, testK t x ∂(ρ : Measure _))) := by
  let F := fun k => ∫ x, testK (u k) x ∂(ν k : Measure _)
  let G := fun k => ∫ x, testK t x ∂(ν k : Measure _)
  have b := testK_cont (Set.Ioo_subset_Icc_self ht)
  have g : Tendsto G atTop (𝓝 (∫ x, testK t x ∂(ρ : Measure _))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hl
      (BoundedContinuousFunction.mkOfCompact ⟨_,b⟩)
  have e : Tendsto (fun k => F k-G k) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [hu.eventually (tube_kernel ht (half_pos he)),
      hu.eventually (Ioo_mem_nhds ht.1 ht.2)] with k hk hk'
    rw [dist_zero_right]
    unfold F G
    rw [← integral_sub ((testK_cont (Set.Ioo_subset_Icc_self hk')).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (b.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))]
    have a := norm_integral_le_of_norm_le_const (μ := (ν k : Measure _))
      (f := fun x => testK (u k) x-testK t x) (C := ε/2)
      (Eventually.of_forall fun x => (hk x).le)
    simpa only [probReal_univ,mul_one] using a.trans_lt (by simp [half_lt_self he])
  simpa only [sub_add_cancel,zero_add] using e.add g

-- REPORTS
end SK
end
end
#check SK.tube_kernel
#print axioms SK.tube_kernel
#check SK.moving_kernel
#print axioms SK.moving_kernel
