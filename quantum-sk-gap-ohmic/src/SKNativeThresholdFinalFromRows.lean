module
public import SKNativeThresholdDilationAttainment

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked
open scoped Topology Classical
namespace SKCold

/-- The source canonical phase interval after the two physical
ordered-response rows and the sharp scalar exclusion. Both global
whole-line continuity claims can be dispensed with, because rate
dilation is checked on the original two-time action and true prior. -/
theorem actual_canonical_threshold_from_rows (μ : ℝ→Measure PathP)
    [∀ r, IsProbabilityMeasure (μ r)] (prior : RateFamily μ)
    (hSize : ∀ r>0,ContainingWindowSizeMono (μ r))
    (hOrd : ∀ r>1, OrderedLineMass (μ r))
    (hUpper : EnhancedLineInverse (μ (19/10)) (19/10))
    (hNo : ¬ (150069/100000 : ℝ)∈PhysicalCapRates μ) :
    let g := PhysicalCapThreshold μ
    PhysicalCapRates μ=Ici g ∧
    (150069/100000 : ℝ)<g ∧ g≤(19/10:ℝ) ∧ g<2 ∧
    lineMass (physicalLineLeast (μ g))=1 ∧
    ∀ r>g,lineMass (physicalLineLeast (μ r))<1 := by
  let S := PhysicalCapRates μ
  let g := PhysicalCapThreshold μ
  let q : ℝ := 150069/100000
  have hU : (19/10:ℝ)∈S := ⟨by norm_num,
    physical_cap_at_upper_test_rate (prior (19/10) (by norm_num)) hUpper⟩
  have hN : S.Nonempty := ⟨_,hU⟩
  have hB : q∈lowerBounds S := by
    intro r hr
    by_contra! h
    exact hNo (physical_cap_rates_up μ prior hr h.le)
  have hBdd : BddBelow S := ⟨q,hB⟩
  have hBg : q≤g := le_csInf hN hB
  have hq1 : (1:ℝ)<q := by norm_num [q]
  have h1 : 1<g := hq1.trans_le hBg
  have hg0 := zero_lt_one.trans h1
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
  have hne : q≠g := by
    intro e
    have hNo' : ¬q∈S := hNo
    exact hNo' (by rw [e]; exact hg)
  have hQg : q<g := lt_of_le_of_ne hBg hne
  have hGupper : g≤(19/10:ℝ) := csInf_le hBdd hU
  have hSat : lineMass (physicalLineLeast (μ g))=1 := by
    apply le_antisymm hg.2.2
    by_contra! hs
    obtain ⟨s,hs1,hsr,hsC⟩ := physical_cap_strict_opens_left_by_dilation μ prior hSize hOrd h1 hg.2.1 hs
    have hsMem : s∈S := ⟨zero_lt_one.trans hs1,hsC⟩
    exact (not_lt_of_ge (csInf_le hBdd hsMem)) hsr
  have hScale : ScaledLineComparison μ := by
    intro r hr a ha C hn t
    exact physicalFreeLineUpdate_dilate_le (prior r hr)
      (prior (a*r) (mul_pos (zero_lt_one.trans ha) hr)) hr ha.le (hSize r hr) hn t
  refine ⟨hI,hQg,hGupper,hGupper.trans_lt (by norm_num),hSat,?_⟩
  intro r hr
  apply (physical_cap_rate_strict_above μ prior hScale hg hr).trans_lt
  rw [hSat,div_lt_iff₀ (div_pos (hg0.trans hr) hg0)]
  simpa only [one_mul] using (lt_div_iff₀ hg0).mpr (by simpa only [one_mul] using hr)

end SKCold
end
#print axioms SKCold.actual_canonical_threshold_from_rows
