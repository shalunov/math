module
public import SKNativeActualOrderedLine
public import SKColdStrictBelowTwoCap

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked
open scoped Topology Classical
namespace SKCold

/-- Unconditional qualitative canonical threshold, with the original
strict cap below two. The case g=1 can be saturated by the ordinary free
mass floor; no strict lower rate exclusion is needed for this identity. -/
theorem original_actual_qualitative_canonical_threshold
    (μ : ℝ→Measure PathP) [∀ r,IsProbabilityMeasure (μ r)] (prior : RateFamily μ) :
    let g := PhysicalCapThreshold μ
    PhysicalCapRates μ=Ici g ∧
    (1:ℝ)≤g ∧ g≤explicitStrictBelowTwoRate ∧ g<2 ∧
    lineMass (physicalLineLeast (μ g))=1 ∧
    ∀ r>g,lineMass (physicalLineLeast (μ r))<1 := by
  let S := PhysicalCapRates μ
  let g := PhysicalCapThreshold μ
  let b := explicitStrictBelowTwoRate
  have hB₀ : 0<b := zero_lt_one.trans explicitStrictBelowTwoRate_bounds.1
  have hU : b∈S := ⟨hB₀,by
    obtain ⟨hI,hC⟩ := original_physical_strict_cap_below_two (prior b hB₀)
    exact ⟨hI,hC.trans (by norm_num [renewalClipSaving])⟩⟩
  have hSize (r : ℝ) (hr : 0<r) : ContainingWindowSizeMono (μ r) :=
    originalContainingWindowSizeMono (prior r hr) hr
  have hOrd (r : ℝ) (hr : 1<r) : OrderedLineMass (μ r) :=
    actual_ordered_line_mass (prior r (zero_lt_one.trans hr)) hr
  have hN : S.Nonempty := ⟨_,hU⟩
  have hB : (1:ℝ)∈lowerBounds S := by
    intro r hr
    by_contra! h
    exact physical_no_cap_below_free_rate (prior r hr.1) hr.1 h hr.2
  have hBdd : BddBelow S := ⟨1,hB⟩
  have hBg : 1≤g := le_csInf hN hB
  have hg0 := zero_lt_one.trans_le hBg
  have hM (r : ℝ) (hr : g<r) : r∈S := by
    obtain ⟨s,hs,hlt⟩ := exists_lt_of_csInf_lt hN hr
    exact physical_cap_rates_up μ prior hs hlt.le
  have hg : g∈S := by
    let a := fun n : ℕ=>1+1/((n:ℝ)+1)
    have ha' (n : ℕ) : 1<a n := by
      have : 0<1/((n:ℝ)+1) := by positivity
      dsimp [a]
      linarith
    have ha : Antitone a := by
      intro n k hnk
      have hnk' : (n:ℝ)+1≤(k:ℝ)+1 := by
        have h : (n:ℝ)≤(k:ℝ) := by exact_mod_cast hnk
        linarith
      have hh : (1:ℝ)/((k:ℝ)+1)≤1/((n:ℝ)+1) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) hnk'
      change (1:ℝ)+1/((k:ℝ)+1)≤1+1/((n:ℝ)+1)
      linarith only [hh]
    have hnat : Tendsto (fun n : ℕ=>(n:ℝ)+1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hlim : Tendsto a atTop (𝓝 1) := by
      simpa only [a,add_zero] using
        (tendsto_const_nhds (x:=(1:ℝ))).add ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop hnat)
    have hC (n : ℕ) : CappedPhysicalLine (μ (a n*g)) :=
      (hM _ (by simpa only [one_mul] using mul_lt_mul_of_pos_right (ha' n) hg0)).2
    exact ⟨hg0,physical_cap_attains_by_exact_dilation μ prior hSize hg0 ha (fun n=>(ha' n).le) hlim hC⟩
  have hI : S=Ici g := by
    ext r
    constructor
    · intro h
      exact csInf_le hBdd h
    · intro h
      exact physical_cap_rates_up μ prior hg h
  have hGupper : g≤b := csInf_le hBdd hU
  have hSat : lineMass (physicalLineLeast (μ g))=1 := by
    apply le_antisymm hg.2.2
    by_cases h1 : 1<g
    · by_contra! hs
      obtain ⟨r,hr1,hrg,hrC⟩ := physical_cap_strict_opens_left_by_dilation μ prior hSize hOrd h1 hg.2.1 hs
      have hrMem : r∈S := ⟨zero_lt_one.trans hr1,hrC⟩
      exact (not_lt_of_ge (csInf_le hBdd hrMem)) hrg
    · have he : g=1 := le_antisymm (le_of_not_gt h1) hBg
      have h := lineMass_mono (ordinaryFreeLine_mass hg0).1 hg.2.1
        (fun t=>by
          have hf := physicalFreeLineUpdate_ge_free (prior g hg0) hg0
            (physicalLineLeast_nonneg (prior g hg0) hg0) t
          rwa [physicalLineLeast_fixed (prior g hg0) hg0] at hf)
      rw [(ordinaryFreeLine_mass hg0).2,he,div_one] at h
      simpa only [he] using h
  have hScale : ScaledLineComparison μ := by
    intro r hr a ha C hn t
    exact physicalFreeLineUpdate_dilate_le (prior r hr)
      (prior (a*r) (mul_pos (zero_lt_one.trans ha) hr)) hr ha.le (hSize r hr) hn t
  refine ⟨hI,hBg,hGupper,hGupper.trans_lt explicitStrictBelowTwoRate_bounds.2,hSat,?_⟩
  intro r hr
  apply (physical_cap_rate_strict_above μ prior hScale hg hr).trans_lt
  rw [hSat,div_lt_iff₀ (div_pos (hg0.trans hr) hg0)]
  simpa only [one_mul] using (lt_div_iff₀ hg0).mpr (by simpa only [one_mul] using hr)

/-- Fully numeric form of the unconditional upper test. The exact
strict lower numerical estimate and the 19/10 improvement are separate. -/
theorem original_actual_qualitative_canonical_threshold_numeric
    (μ : ℝ→Measure PathP) [∀ r,IsProbabilityMeasure (μ r)] (prior : RateFamily μ) :
    let g := PhysicalCapThreshold μ
    PhysicalCapRates μ=Ici g ∧
    (1:ℝ)≤g ∧ g≤2-1/134217728 ∧ g<2 ∧
    lineMass (physicalLineLeast (μ g))=1 ∧
    ∀ r>g,lineMass (physicalLineLeast (μ r))<1 := by
  have he : explicitStrictBelowTwoRate=(2:ℝ)-1/134217728 := by
    norm_num [explicitStrictBelowTwoRate,renewalClipSaving]
  simpa only [he] using original_actual_qualitative_canonical_threshold μ prior

end SKCold
end
#print axioms SKCold.original_actual_qualitative_canonical_threshold
#print axioms SKCold.original_actual_qualitative_canonical_threshold_numeric
