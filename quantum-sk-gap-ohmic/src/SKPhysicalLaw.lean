module
public import SKDiagonalTest

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {β Γ t : ℝ} {ν : ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure CompactX}
variable {c : ℝ → ℝ} {D : Set ℝ}
variable {n : ℕ} {hg : 0 ≤ Γ} {hb : 0 < β} {μ : ProbabilityMeasure (GridSpace β)}
variable {N : ℕ → ℕ}

theorem pair_transfer (pos : ∀ k, 0 < N k) (hb : 0 < β)
    (h : WeakInProb (fun k => disorder (N k)) (fun k => orderedSpectrum (pos k) Γ β) ν) :
    WeakInProb (fun k => bondLaw (N k)) (fun k => bondSpectrum (pos k) Γ β) ν := by
  intro U hu
  refine small_mono (F := fun k => {J | bondSpectrum (pos k) Γ β J ∉ interior U})
    ?_ (by intro k J e v;exact e (interior_subset v))
  have a := h (interior U) (interior_mem_nhds.mpr hu)
  apply Tendsto.congr _ a
  intro k
  have m : MeasurableSet {J | bondSpectrum (pos k) Γ β J ∉ interior U} :=
    ((isOpen_interior.preimage (bond_spectrum_cont (pos k) Γ hb)).isClosed_compl).measurableSet
  dsimp only
  rw [← original_law,Measure.map_apply (measurable_pi_lambda _ coupling_meas) m]
  simp_rw [original_spectrum];rfl

theorem physical_after_selection (h : FixedLag hg hb c)
    (hN : Tendsto N atTop atTop) (pos : ∀ k, 0 < N k) :
    NormalLag β c ∧ ∃ ν, SpectralLimit β c ν ∧
      (∀ t ∈ Icc 0 β, NearReal (fun k => disorder (N k))
        (fun k g => thermalLag β (orderedSpectrum (pos k) Γ β g) t) (c t)) ∧
      WeakInProb (fun k => bondLaw (N k)) (fun k => bondSpectrum (pos k) Γ β) ν ∧
      WeakInProb (fun k => disorder (N k)) (fun k => orderedSpectrum (pos k) Γ β) ν ∧
      Tendsto (fun k => meanSpectrum (pos k) Γ hb) atTop (𝓝 ν) := by
  have a (t : ℝ) (ht : t ∈ Icc 0 β) := joint_to_sample hg hb ht pos ((fixed_error h ht).comp hN)
  obtain ⟨m,b,d⟩ := dense_in_probability (v := fun k => orderedSpectrum (pos k) Γ β)
    hb (fixed_normal h) (fun k _ => spectrum_support (pos k) _ _ _)
    (Set.Subset.refl (Ioo 0 β)) subset_closure (fun t ht => a t (Ioo_subset_Icc_self ht))
  refine ⟨fixed_normal h,m,b,a,pair_transfer pos hb d,d,grid_exhaustion hg hb hN ?_⟩
  intro φ hp ρ l
  have s := hN.comp hp.tendsto_atTop
  have f := fixed_mean h (show GridLimit hg hb ρ from ⟨N ∘ φ,s,l⟩)
  exact mean_along_grid s (fun k => pos (φ k)) l
    ⟨b.1.prob,b.1.support,fun t ht => (f ht).trans (b.1.value t ht)⟩

theorem closed_endpoints (hb : 0 < β) (h : SpectralLimit β c ν) :
    c 0 = 1 ∧ c β = 1 ∧ (∀ t ∈ Icc 0 β, c (β-t) = c t) ∧
    ∀ t ∈ Icc 0 β, (c t : ℂ) = ∫ x, Micro.kms β t x ∂(ν : Measure ℝ) := by
  have s (t : ℝ) (ht : t ∈ Icc 0 β) : c (β-t) = c t := by
    rw [h.1.value _ ⟨sub_nonneg.mpr ht.2,sub_le_self β ht.1⟩,h.1.value _ ht]
    exact integral_congr_ae (Eventually.of_forall fun x => by
      rw [thermal,thermal,sub_sub_cancel,add_comm (Real.exp _)])
  have u : (0:ℝ) ∈ Icc 0 β := ⟨le_rfl,hb.le⟩
  have a := (h.1.value _ u).trans (thermal_normal hb h.1.support).start
  refine ⟨a,by simpa only [sub_zero] using (s 0 u).trans a,s,fun t ht => ?_⟩
  rw [h.1.value _ ht,← integral_complex_ofReal]
  exact integral_congr_ae (Eventually.of_forall (thermal_kms β t))

-- REPORTS
end SK
end
end
#check SK.pair_transfer
#print axioms SK.pair_transfer
#check SK.physical_after_selection
#print axioms SK.physical_after_selection
#check SK.closed_endpoints
#print axioms SK.closed_endpoints
