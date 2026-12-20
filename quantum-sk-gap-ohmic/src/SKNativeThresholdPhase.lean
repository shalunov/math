module
public import SKNativeThresholdRate
public import SKNativeThresholdEndpoints

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked
open scoped ENNReal Topology Classical
namespace SKCold

variable (μ : ℝ → Measure PathP) [∀ r, IsProbabilityMeasure (μ r)]

def RateFamily : Prop := ∀ r>0, RateP r (μ r)

def PhysicalCapRates : Set ℝ := {r | 0<r ∧ CappedPhysicalLine (μ r)}

def PhysicalCapThreshold : ℝ := sInf (PhysicalCapRates μ)

/-- The physical action is quadratic in the time change: the exact
source identity gives this one-sided consequence for faster rates and
a Markov prior on each rate. The mass effect is kept separate. -/
def ScaledLineComparison : Prop :=
  ∀ r>0, ∀ a>1, ∀ C : ColdIterBath, (∀ t,0≤C.val t) → ∀ t,
    (physicalFreeLineUpdate (μ (a*r)) (coldDilate a C)).val t≤
      (physicalFreeLineUpdate (μ r) C).val (a*t)

theorem increasing_depth_mass_cap {F : ℕ→ColdIterBath} {b : ℝ}
    (hb : 0≤b) (hn : ∀ j t,0≤(F j).val t) (hmono : ∀ t,Monotone (fun j=>(F j).val t))
    (h : ∀ n, Integrable (F n).val ∧ lineMass (F n)≤b) :
    Integrable (depthSupBath F).val ∧ lineMass (depthSupBath F)≤b := by
  let C := depthSupBath F
  have hCn := depthSupBath_nonneg F hn
  have hD (t : ℝ) : ENNReal.ofReal (C.val t)=⨆ j,ENNReal.ofReal ((F j).val t) := by
    exact tendsto_nhds_unique (ENNReal.tendsto_ofReal (depthSupBath_tendsto F t (hmono t)))
      (tendsto_atTop_iSup (fun j k hjk=>ENNReal.ofReal_le_ofReal (hmono t hjk)))
  have hB : (∫⁻ t,ENNReal.ofReal (C.val t))≤ENNReal.ofReal b := by
    simp_rw [hD]
    rw [lintegral_iSup (fun j => (F j).property.1.ennreal_ofReal)
      (fun j k hkj t => ENNReal.ofReal_le_ofReal (hmono t hkj))]
    apply iSup_le
    intro j
    rw [← ofReal_integral_eq_lintegral_ofReal (h j).1 (Eventually.of_forall (hn j))]
    exact ENNReal.ofReal_le_ofReal (h j).2
  have hI : Integrable C.val := ⟨C.property.1.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hCn)).mpr
      (hB.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hI,(ENNReal.ofReal_le_ofReal_iff hb).mp ?_⟩
  exact (ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall hCn)).trans_le hB

/-- Qualitative upper-interval monotonicity does not even require
dilation: it is a direct physical free-backbone comparison. -/
theorem physical_cap_rates_up (prior : RateFamily μ) {r s : ℝ}
    (hr : r∈PhysicalCapRates μ) (hrs : r≤s) : s∈PhysicalCapRates μ := by
  have hs := hr.1.trans_le hrs
  let C := physicalLineLeast (μ r)
  have hn := physicalLineLeast_nonneg (prior r hr.1) hr.1
  have hSuper (t : ℝ) : (physicalFreeLineUpdate (μ s) C).val t≤C.val t :=
    (physicalFreeLineUpdate_antitone_rate (prior r hr.1) (prior s hs) hr.1 hrs hn t).trans_eq
      (physicalLineLeast_fixed (prior r hr.1) hr.1 t)
  have h := physicalLineLeast_mass_cap_of_super (prior s hs) hs hn hr.2.1 hSuper
  exact ⟨hs,h.1,h.2.trans hr.2.2⟩

theorem physical_cap_rate_strict_above (prior : RateFamily μ) (hScale : ScaledLineComparison μ)
    {r s : ℝ} (hr : r∈PhysicalCapRates μ) (hrs : r<s) :
    lineMass (physicalLineLeast (μ s))≤lineMass (physicalLineLeast (μ r))/(s/r) := by
  let C := physicalLineLeast (μ r)
  let a := s/r
  have hA : 1<a := (lt_div_iff₀ hr.1).mpr (by simpa only [one_mul] using hrs)
  have hs := hr.1.trans hrs
  have hA0 := zero_lt_one.trans hA
  have haS : a*r=s := div_mul_cancel₀ s hr.1.ne'
  have hn := physicalLineLeast_nonneg (prior r hr.1) hr.1
  have hSuper (t : ℝ) : (physicalFreeLineUpdate (μ s) (coldDilate a C)).val t≤(coldDilate a C).val t := by
    have h := hScale r hr.1 a hA C hn t
    have he := congrArg (fun z : ℝ=>(physicalFreeLineUpdate (μ z) (coldDilate a C)).val t) haS
    exact he.symm.le.trans (h.trans_eq (physicalLineLeast_fixed (prior r hr.1) hr.1 (a*t)))
  have h := physicalLineLeast_mass_cap_of_super (prior s hs) hs
    (fun t=>hn (a*t)) (coldDilate_integrable hA0 hr.2.1) hSuper
  have hm := h.2
  rwa [coldDilate_mass C hA0] at hm

end SKCold
end
#print axioms SKCold.increasing_depth_mass_cap
#print axioms SKCold.physical_cap_rates_up
#print axioms SKCold.physical_cap_rate_strict_above
