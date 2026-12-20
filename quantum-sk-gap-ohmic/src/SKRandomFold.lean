module
public import SKSpectralMean

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {β Γ t : ℝ} {ν : ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure CompactX}
variable {c : ℝ → ℝ} {D : Set ℝ}
variable {n : ℕ} {hg : 0 ≤ Γ} {hb : 0 < β} {μ : ProbabilityMeasure (GridSpace β)}

def validProfiles (Γ : ℝ) (hb : 0 < β) : Set (GridSpace β) :=
  {z | GridGood Γ hb z ∧ ∃! m, FoldedLaw β (profile Γ hb z) m}

def selectedSpectrum (Γ : ℝ) (hb : 0 < β) (z : validProfiles Γ hb) : SpectrumP :=
  ⟨z.property.2.exists.choose,z.property.2.exists.choose_spec.prob⟩

theorem selected_law (Γ : ℝ) (hb : 0 < β) (z : validProfiles Γ hb) :
    FoldedLaw β (profile Γ hb z.val) (selectedSpectrum Γ hb z : Measure ℝ) :=
  z.property.2.exists.choose_spec

theorem interior_ticks (hb : 0 < β) :
    Ioo 0 β ⊆ closure (ticks β ∩ Ioo 0 β) := by
  intro t ht
  have h := lower_tendsto hb (Ioo_subset_Icc_self ht)
  exact mem_closure_of_tendsto h
    ((h.eventually (Ioo_mem_nhds ht.1 ht.2)).mono fun i hi => ⟨(lowerTick hb i t).property,hi⟩)

theorem selected_cont (hg : 0 ≤ Γ) (hb : 0 < β) : Continuous (selectedSpectrum Γ hb) := by
  refine continuous_iff_continuousAt.mpr fun z => tendsto_nhds_iff_seq_tendsto.mpr fun u h => ?_
  have hc : NormalLag β (profile Γ hb z.val) :=
    ⟨(profile_cont hg hb _).continuousOn,
      (profile_tick hg z.property.1 (origin hb)).trans (z.property.1.diag _)⟩
  have l (t : ℝ) (ht : t ∈ ticks β ∩ Ioo 0 β) :
      Tendsto (fun k => thermalLag β (selectedSpectrum Γ hb (u k)) t) atTop
        (𝓝 (profile Γ hb z.val t)) := by
    let a : Tick β := ⟨t,ht.1⟩
    rw [show profile Γ hb z.val t = _ from profile_tick hg z.property.1 a]
    refine (((read_cont (origin hb) a).comp continuous_subtype_val).tendsto z |>.comp h).congr
      fun k => ?_
    exact (profile_tick hg (u k).property.1 a).symm.trans
      ((selected_law Γ hb (u k)).value _ (Ioo_subset_Icc_self ht.2))
  obtain ⟨m,a,b⟩ := dense_lag_limit (u := selectedSpectrum Γ hb ∘ u) hb hc
    (fun k => (selected_law Γ hb (u k)).support) inter_subset_right (interior_ticks hb) l
  rw [show selectedSpectrum Γ hb z = m from
    ProbabilityMeasure.toMeasure_injective (a.2 _ (selected_law Γ hb z))]
  exact b

theorem measurable_random_law (hl : GridLimit hg hb μ) :
    ∃ f : GridSpace β → SpectrumP, Measurable (fun z => (f z : Measure ℝ)) ∧
      ∀ᵐ z ∂(μ : Measure _), FoldedLaw β (profile Γ hb z) (f z : Measure ℝ) := by
  let p := validProfiles Γ hb
  have a : ∀ᵐ z ∂(μ : Measure _), z ∈ p :=
    (realization_folded hl).mono fun _ h => ⟨h.1,h.2.2⟩
  obtain ⟨z,hz⟩ := a.exists
  let s := (toMeasurable (μ : Measure _) pᶜ)ᶜ
  have hs : MeasurableSet s := (measurableSet_toMeasurable ..).compl
  have l : s ⊆ p := compl_subset_comm.mp (subset_toMeasurable _ _)
  have b : ∀ᵐ y ∂(μ : Measure _), y ∈ s := by
    rw [ae_iff]
    change (μ : Measure _) sᶜ = 0
    rw [show sᶜ = toMeasurable (μ : Measure _) pᶜ from compl_compl _,measure_toMeasurable]
    exact ae_iff.mp a
  let r : GridSpace β → ↥p := fun y =>
    ⟨s.piecewise id (fun _ => z) y,by
      by_cases e : y ∈ s
      · rw [piecewise_eq_of_mem _ _ _ e];exact l e
      rw [piecewise_eq_of_notMem _ _ _ e];exact hz⟩
  have mr : Measurable r := (measurable_id.piecewise hs measurable_const).subtype_mk
  refine ⟨selectedSpectrum Γ hb ∘ r,(kernel_meas (selected_cont hg hb)).comp mr,?_⟩
  filter_upwards [b] with y hy
  have e : (r y).val = y := piecewise_eq_of_mem s id (fun _ => z) hy
  simpa only [Function.comp_apply,e] using selected_law Γ hb (r y)

-- REPORTS
end SK
end
end
#check SK.selected_law
#print axioms SK.selected_law
#check SK.interior_ticks
#print axioms SK.interior_ticks
#check SK.selected_cont
#print axioms SK.selected_cont
#check SK.measurable_random_law
#print axioms SK.measurable_random_law
