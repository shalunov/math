module
public import SKLagTests

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {β Γ t : ℝ} {ν : ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure CompactX}
variable {c : ℝ → ℝ} {D : Set ℝ}

theorem lag_no_escape (hb : 0 < β) (hc : NormalLag β c) (h : LagMatch β c ρ) :
    atFinite ρ := by
  have u : (0:ℝ) ∈ closure (Ioo 0 β) := by rw [closure_Ioo hb.ne]; exact ⟨le_rfl,hb.le⟩
  have := mem_closure_iff_nhdsWithin_neBot.mp u
  have a := ((hc.cont _ (show (0:ℝ) ∈ Icc 0 β from ⟨le_rfl,hb.le⟩)).mono
    Ioo_subset_Icc_self).tendsto
  rw [hc.start] at a
  have v : 1 ≤ (ρ : Measure CompactX).real {x | 0 < x.val} :=
    le_of_tendsto a (eventually_mem_nhdsWithin.mono fun t ht =>
      (h t ht).symm.trans_le (interior_mass hb ρ ht))
  rw [atFinite,ae_iff]
  apply (measureReal_eq_zero_iff (by finiteness)).mp
  have s : MeasurableSet {x : CompactX | 0 < x.val} :=
    measurableSet_lt measurable_const measurable_subtype_coe
  apply le_antisymm _ measureReal_nonneg
  rw [show {x : CompactX | ¬0 < x.val} = {x : CompactX | 0 < x.val}ᶜ from rfl,
    measureReal_compl s,probReal_univ]
  exact sub_nonpos.mpr v

theorem thermal_unit (hb : 0 < β) (ht : t ∈ Icc 0 β) {x : ℝ} (hx : 0 ≤ x) :
    thermal β t x ∈ Icc (0:ℝ) 1 := by
  have a := fromX_test hb t (freqX β x) (Real.exp_pos _)
  rw [freq_inverse hb hx] at a
  rw [a]
  exact testK_unit ⟨div_nonneg ht.1 hb.le,(div_le_one hb).mpr ht.2⟩ _

theorem thermal_normal (hb : 0 < β) (h : NonnegFreq ν) :
    NormalLag β (thermalLag β ν) := by
  constructor
  · intro t ht
    apply tendsto_iff_seq_tendsto.mpr
    intro u hu
    have a := tendsto_nhdsWithin_iff.mp hu
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
    · exact Eventually.of_forall fun i => (thermal_kernel_cont β (u i)).aestronglyMeasurable
    · exact a.2.mono fun i hi => h.mono fun x hx => by
        have b := thermal_unit hb hi hx
        simpa only [Real.norm_eq_abs,abs_of_nonneg b.1] using! b.2
    · exact integrable_const _
    · exact Eventually.of_forall fun x =>
        (show Continuous (fun v => thermal β v x) by
          unfold thermal;exact Continuous.div_const (by fun_prop) _).continuousAt.tendsto.comp a.1
  · have u : thermal β 0 = fun _ => 1 := by
      ext x;simp [thermal];positivity
    simp [thermalLag,u]

theorem match_law (hb : 0 < β) (hc : NormalLag β c) (h : LagMatch β c ρ) :
    FoldedLaw β c (decode β ρ : Measure ℝ) := by
  have s := decode_support hb ρ
  refine ⟨inferInstance,s,fun t ht => ?_⟩
  have u : t ∈ closure (Ioo 0 β) := by rw [closure_Ioo hb.ne];exact ht
  have := mem_closure_iff_nhdsWithin_neBot.mp u
  exact tendsto_nhds_unique ((hc.cont _ ht).mono Ioo_subset_Icc_self).tendsto
    (((thermal_normal hb s).cont _ ht).mono Ioo_subset_Icc_self |>.tendsto |>.congr'
      (eventually_mem_nhdsWithin.mono fun v hv =>
        (decode_test hb (lag_no_escape hb hc h) v).trans (h v hv)))

theorem match_dense (hb : 0 < β) (hc : NormalLag β c) (hd : D ⊆ Ioo 0 β)
    (hd' : Ioo 0 β ⊆ closure D) (h : ∀ t ∈ D, compactLag β ρ t = c t) :
    LagMatch β c ρ := by
  intro t ht
  have := mem_closure_iff_nhdsWithin_neBot.mp (hd' ht)
  exact tendsto_nhds_unique (((lag_time_cont hb ρ _ ht).mono hd).tendsto)
    (((hc.cont _ (Ioo_subset_Icc_self ht)).mono (hd.trans Ioo_subset_Icc_self)).tendsto.congr'
      (eventually_mem_nhdsWithin.mono fun v hv => (h v hv).symm))

-- REPORTS
end SK
end
end
#check SK.lag_no_escape
#print axioms SK.lag_no_escape
#check SK.thermal_unit
#print axioms SK.thermal_unit
#check SK.thermal_normal
#print axioms SK.thermal_normal
#check SK.match_law
#print axioms SK.match_law
#check SK.match_dense
#print axioms SK.match_dense
