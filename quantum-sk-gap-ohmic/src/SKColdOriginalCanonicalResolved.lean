module

public import SKColdOriginalCanonicalGapIntegrated
public import ResolvedChapter

@[expose] public section


noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked
open scoped Classical ENNReal Topology
namespace SKCold

/-- The same canonical law has an absolutely continuous frequency density
throughout the capped phase. The additional resolved critical conclusion
is local L¹ scaling, separate from the integrated growth and Laplace tail. -/
theorem original_canonical_density_of_physical_integrated
    {Γ : ℝ} {C : ColdIterBath} (s : PhysicalPicardSpectrum Γ C.val)
    (σ : Measure ℝ) [IsFiniteMeasure σ] (d : CanonicalGapIntegratedAt s σ) :
    (s.law : Measure ℝ) ≤ ENNReal.ofReal (1/Real.pi) • (volume : Measure ℝ) ∧
    (s.law : Measure ℝ) ≪ volume ∧
    (lineMass C=1 → OhmicDensityLocalL1 (s.law : Measure ℝ) (Real.sqrt (Transfer.slope (Transfer.proper σ)))) := by
  let ρ : Measure ℝ := s.law
  let ν : Measure Unit := Measure.dirac ()
  let σi : Unit → Measure ℝ := fun _=>σ
  let G : Unit → ℝ → ℝ := fun _=>C.val
  let Z : ℝ → ℝ := fun _=>0
  let B := Real.sqrt (Transfer.slope (Transfer.proper σ))
  let _ : ∀ i,IsFiniteMeasure (σi i) := fun _=>inferInstanceAs (IsFiniteMeasure σ)
  have base : Base6 ρ ν G C.val Z σi 1 (Γ-(∫ t,C.val t))⁻¹ := d.source
  obtain ⟨γ,hγ,g⟩ := makeCond6 base
  let _ : ∀ i,IsFiniteMeasure (γ i) := hγ
  have hLine : Passive.line ρ=C.val := (funext s.lag).symm
  have hFb : fb6 ρ 1=C.val := by
    funext t
    simp [fb6,hLine]
  have l : Removal G (fb6 ρ 1) σi := by
    rw [hFb]
    exact base.full
  have ch := physicalChannel6 base g l
  obtain ⟨_,hDom,hAc,_,_,_⟩ := Passive.passive_density ch one_pos
  refine ⟨by simpa only [Real.sqrt_one,mul_one] using hDom,hAc,?_⟩
  intro hAt
  obtain ⟨h2,h52,hB,_,hLimit,hCum,_⟩ := d.critical hAt
  have hI : (∫ t,C.val t)=1 := hAt
  have hχ : (∫ w,2/w ∂ρ)=1 := ((Transfer.spectral_integral base.a.positive base.st.time).2.1).symm.trans
    (by simpa only [hLine] using hI)
  have hL : Tendsto (fun x=>Passive.loss ρ x/x) (𝓝[>] 0) (𝓝 B) := by
    have he : Passive.loss ρ = fun x=>1-Passive.axis ρ x := by
      funext x
      unfold Passive.loss
      rw [hχ]
    simp_rw [he]
    exact hLimit
  have hUM (x : ℝ) (hm : Transfer.HasMoment x (Transfer.proper σ)) :
      Transfer.UniformMoment (fun i=>Transfer.proper (σi i)) x :=
    ⟨max 0 (Transfer.moment x (Transfer.proper σ)),le_max_left _ _,
      fun _=>⟨hm,le_max_right _ _⟩⟩
  have hSlow := assembleSlow6 base l (hUM 2 h2) (hUM (5/2) h52) hB hL
  have hLoad : Passive.loading ν (Transfer.susc G) 1 =1 := by
    simp [Passive.loading,ν,Transfer.susc,G,hI]
  have hCube : 0<(1:ℝ)^2*um6 ν G 3 := by
    simp [um6,ν,Transfer.susc,G,hI]
  have hN : Transfer.half (Transfer.dm Z)=0 := by
    have he : Transfer.dm Z=0 := by unfold Transfer.dm Z; simp
    rw [he]
    simp [Transfer.half]
  have hTarget : B^2=(∫ i,target6 σi G Z i ∂ν)/((1:ℝ)^2*um6 ν G 3) := by
    have hSP : 0≤Transfer.slope (Transfer.proper σ) := (Real.sqrt_pos.mp hB).le
    rw [show B^2=Transfer.slope (Transfer.proper σ) from Real.sq_sqrt hSP]
    simp [target6,um6,ν,Transfer.susc,G,hI,σi,hN]
  have hs : Local6 ρ B := fun _ _ ha hb=>resolvedSeq6 base g hSlow hLoad hCube hB hTarget ha hb
  exact resolvedL1_6 hAc hB hs hCum

theorem original_critical_canonical_resolved
    (μ : ℝ→Measure PathP) [∀ r,IsProbabilityMeasure (μ r)] (prior : RateFamily μ) :
    let g := PhysicalCapThreshold μ
    ∃ s : PhysicalPicardSpectrum g (physicalLineLeast (μ g)).val, ∃ σ : Measure ℝ,
      IsFiniteMeasure σ ∧ (∀ᵐ w ∂σ,0<w) ∧
      let B := Real.sqrt (Transfer.slope (Transfer.proper σ))
      0<B ∧ (s.law : Measure ℝ) ≪ volume ∧ OhmicDensityLocalL1 (s.law : Measure ℝ) B := by
  intro g
  obtain ⟨hI,hq,hqg,_,hAt,_⟩ := original_canonical_strict_threshold_interval μ prior
  have hCap : g∈PhysicalCapRates μ := by
    rw [hI]
    exact Set.mem_Ici.mpr (le_refl (g : ℝ))
  obtain ⟨s,σ,hm,hp,_,d⟩ := original_capped_canonical_gap_integrated
    (prior g hCap.1) (hq.trans hqg) hCap.2
  let _ : IsFiniteMeasure σ := hm
  obtain ⟨_,hac,hr⟩ := original_canonical_density_of_physical_integrated s σ d
  exact ⟨s,σ,hm,hp,(d.critical hAt).2.2.1,hac,hr hAt⟩

end SKCold
#print axioms SKCold.original_canonical_density_of_physical_integrated
#print axioms SKCold.original_critical_canonical_resolved
