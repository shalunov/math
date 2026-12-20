module

public import SKColdCanonicalProperRenewal
public import SKColdOpenCanonicalLag
public import DLRConsequences
public import PosteriorMarked
public import SlowPhysical
public import Mathlib.MeasureTheory.Measure.Support

@[expose] public section


noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked
open scoped Classical ENNReal Topology
namespace SKCold

/-- Pure original zero-bias one-site specialization of the checked slow-bath
setup. No new fictitious conditionals are added. -/
abbrev OriginalCanonicalBaseAt {Γ : ℝ} {C : ColdIterBath}
    (s : PhysicalPicardSpectrum Γ C.val) (σ : Measure ℝ) : Prop :=
  Marked.Base6 (s.law : Measure ℝ) (Measure.dirac (()))
    (fun _ : Unit=>C.val) C.val (fun _=>0) (fun _=>σ)
    1 (Γ-(∫ t,C.val t))⁻¹

/-- Exact integrated conclusions for the same positive original proper
measure and the canonical probability on the cold line. This does not
claim any resolved density limit. -/
structure CanonicalGapIntegratedAt {Γ : ℝ} {C : ColdIterBath}
    (s : PhysicalPicardSpectrum Γ C.val) (σ : Measure ℝ) : Prop where
  source : OriginalCanonicalBaseAt s σ
  no_elastic : (s.law : Measure ℝ) {0}=0
  strictly_stable : lineMass C<1 →
    Passive.Gap (s.law : Measure ℝ) ∧ Passive.ExpMoment (s.law : Measure ℝ)
  critical : lineMass C=1 →
    let P := Transfer.proper σ
    let B := Real.sqrt (Transfer.slope P)
    Transfer.HasMoment 2 P ∧ Transfer.HasMoment (5/2) P ∧
    0<B ∧ B^2=2*(∫ t,t^2 ∂P) ∧
    Tendsto (fun x=>(1-Passive.axis (s.law : Measure ℝ) x)/x) (𝓝[>] 0) (𝓝 B) ∧
    Tendsto (fun x=>(s.law : Measure ℝ).real (Set.Ioc 0 x)/x^2) (𝓝[>] 0) (𝓝 (B/(2*Real.pi))) ∧
    Tendsto (fun t=>t^2*C.val t) atTop (𝓝 (B/Real.pi))

/-- Consumes the actual finite matched marked diagram and the literal
original Schur removal, not abstract regularity/edge premises. The
conditional space is the single original zero-field site. -/
theorem original_capped_canonical_gap_integrated
    {m : Measure PathP} [IsProbabilityMeasure m] {Γ : ℝ}
    (prior : RateP Γ m) (hΓ : 1<Γ) (hc : CappedPhysicalLine m) :
    let C := physicalLineLeast m
    ∃ s : PhysicalPicardSpectrum Γ C.val, ∃ σ : Measure ℝ,
      IsFiniteMeasure σ ∧ (∀ᵐ w ∂σ, 0<w) ∧
      Transfer.Removal (fun _ : Unit=>C.val) C.val (fun _=>σ) ∧
      CanonicalGapIntegratedAt s σ := by
  intro C
  obtain ⟨s,σ,hσ,hσp,_,hRem,_⟩ := original_capped_physical_proper_renewal prior hΓ hc
  let _ : IsFiniteMeasure σ := hσ
  let ρ : Measure ℝ := s.law
  let ν : Measure Unit := Measure.dirac ()
  let σi : Unit→Measure ℝ := fun _=>σ
  let hσi : ∀ i, IsFiniteMeasure (σi i) := fun _=>hσ
  let G : Unit→ℝ→ℝ := fun _=>C.val
  let P : Unit→Measure ℝ := fun i=>Transfer.proper (σi i)
  let Z : ℝ→ℝ := fun _=>0
  let χ : ℝ := lineMass C
  have ha : 0<Γ := zero_lt_one.trans hΓ
  have hi : Integrable C.val := hc.1
  have hχg : (∫ t,C.val t)<Γ := hc.2.trans_lt hΓ
  have hp := s.positive_of_integrable hi
  have hρnz : ρ≠0 := by
    intro h
    have hOne : ρ univ=1 := measure_univ
    simp [h] at hOne
  have hInelastic : Passive.Inelastic ρ := ⟨hp,hρnz⟩
  have hL : Passive.line ρ=C.val := (funext s.lag).symm
  have hS : Spectral C.val := s.toSpectral hi
  have hG (_i : Unit) : Spectral (G _i) := hS
  have hM : Measurable (Function.uncurry G) := C.property.1.comp measurable_snd
  have hMean (t : ℝ) : (∫ i,G i t ∂ν)=Passive.line ρ t := by
    rw [hL]
    simp [G,ν]
  have hLocal : LocalInput proofGridP Γ 0 C.val C.val :=
     original_canonical_proper_local_input prior ha proofGridP hi hS hχg
  have hRows (i : Unit) : Nonempty (Transfer.Mesh Γ C.val (G i)) :=
    Transfer.assemble_mesh hi hχg hLocal (Marked.markedBound ha hS hi hχg proofGridP 0)
  let _ : ∀ i,IsFiniteMeasure (σi i) := hσi
  obtain ⟨hStat,hBd⟩ := Transfer.construct_stationary (ν:=ν) (σ:=σi)
    hM hMean hG hS hi ha hχg (fun _=>hLocal.freeBound) hRem
  have hDiagram : Transfer.Diagram Γ C.val P := Transfer.from_mesh hStat hG hS hi hRem hRows
  have hBath : Transfer.Bath ρ 1 Z C.val := by
    refine ⟨zero_le_one,fun _=>le_rfl,measurable_const,integrable_zero ℝ ℝ volume,⟨0,le_rfl,?_⟩,?_⟩
    · intro t
      simp [Z]
    · intro t
      simp [Z,hL]
  obtain ⟨hD,_,_,hTrial,hMom⟩ :=
    Transfer.line_inputs hInelastic hStat hBath hG hS ha hχg hBd hDiagram
  have hLoad : Passive.loading ν (Transfer.susc G) 1=χ^2 := by
    simp [Passive.loading,Transfer.susc,G,ν,χ,lineMass]
  have hBase : OriginalCanonicalBaseAt s σ :=
    ⟨hInelastic,hG,hS,hi,Marked.zero_spectral,hBath,hStat,hD.toStatic,hBd,hRem⟩
  refine ⟨s,σ,hσ,hσp,hRem,⟨hBase,Passive.no_zero hInelastic,?_,?_⟩⟩
  · intro hStrict
    have h0 : 0≤χ := integral_nonneg (Transfer.spectral_basic hS).2
    have hLt : χ<1 := hStrict
    have hlt : Passive.loading ν (Transfer.susc G) 1<1 := by
      rw [hLoad]
      nlinarith [mul_pos (sub_pos.mpr hLt) (by linarith : 0<1+χ)]
    exact Passive.stable_gap hInelastic hD.toStatic h0 zero_le_one hlt hTrial
  · intro hEq
    have hEq' : χ=1 := hEq
    have hCritical : Passive.loading ν (Transfer.susc G) 1=1 := by rw [hLoad,hEq']; norm_num
    obtain ⟨hMom2,_,_,_,h2,h52⟩ := hMom hCritical
    obtain ⟨hPos,hSlope,hCumulative⟩ := Passive.critical_integrated hD hMom2 hCritical
    have hDzero : dm Z=0 := by unfold dm Z; simp
    have hHalfZero : Transfer.half (dm Z)=0 := by rw [hDzero]; simp [Transfer.half]
    have hOne : (∫ t,C.val t)=1 := hEq
    have hCoefficient :
        Passive.coefficient ν (Transfer.susc G) (fun i=>Transfer.slope (P i))
          (Transfer.half (dm Z)) 1 = Real.sqrt (Transfer.slope (Transfer.proper σ)) := by
      rw [hHalfZero]
      simp [Passive.coefficient,Transfer.susc,G,P,σi,ν,hOne]
    rw [hCoefficient] at hPos hSlope hCumulative
    have hLap := Passive.lap_limit hInelastic (s.susceptibility hi).1 hPos.le hSlope
    have hχspec : (∫ w,2/w ∂(s.law : Measure ℝ))=1 :=
      (s.susceptibility hi).2.symm.trans hOne
    have hMassP : Transfer.mass (Transfer.proper σ)=1/2 := by
      have h0 : Transfer.mc (Transfer.dm C.val) 0=1 := by
        rw [Transfer.mc,Transfer.dm_int (Transfer.spectral_basic hS).1 (Transfer.spectral_basic hS).2]
        simpa using hOne
      have hPi : Transfer.stieltjes σ 0 = Transfer.mc (Transfer.dm C.val) 0 /
          (1+Transfer.mc (Transfer.dm C.val) 0*Transfer.mc (Transfer.dm C.val) 0) := (hRem ()).2 0
      rw [h0] at hPi
      have hPC := (Transfer.proper_data hσp).2.2 0
      have hm : Transfer.mc (Transfer.proper σ) 0=Transfer.mass (Transfer.proper σ) := by
        simp [Transfer.mc,Transfer.mass]
      rw [hm,hPi] at hPC
      norm_num at hPC ⊢
      exact hPC
    obtain ⟨_,_,h2All⟩ := h2
    obtain ⟨_,_,h52All⟩ := h52
    refine ⟨(h2All ()).1,(h52All ()).1,hPos,?_,?_,hCumulative,?_⟩
    · have hSP : 0≤Transfer.slope (Transfer.proper σ) := (Real.sqrt_pos.mp hPos).le
      rw [Real.sq_sqrt hSP,Transfer.slope,hMassP,Transfer.half]
      ring
    · have hχρ : (∫ w,2/w ∂ρ)=1 := hχspec
      have hsAxis : Passive.loss ρ = fun x=>1-Passive.axis ρ x := by
        funext x
        unfold Passive.loss
        rw [hχρ]
      simp_rw [hsAxis] at hSlope
      exact hSlope
    · simpa only [hL] using hLap

/-- The exact actual canonical rate interval, with no additional proper row,
moment, or spectral-fit assumption. Critical integrated and strictly stable
statements are disjoint; the theorem is not a global many-spin gap. -/
theorem original_canonical_gap_integrated_entire_interval
    (μ : ℝ→Measure PathP) [∀ r,IsProbabilityMeasure (μ r)] (prior : RateFamily μ) :
    let g := PhysicalCapThreshold μ
    (∀ r>g, ∃ s : PhysicalPicardSpectrum r (physicalLineLeast (μ r)).val,
      Passive.Gap (s.law : Measure ℝ) ∧ Passive.ExpMoment (s.law : Measure ℝ)) ∧
    ∃ s : PhysicalPicardSpectrum g (physicalLineLeast (μ g)).val, ∃ σ : Measure ℝ,
      IsFiniteMeasure σ ∧ (∀ᵐ w ∂σ,0<w) ∧
      let P := Transfer.proper σ
      let B := Real.sqrt (Transfer.slope P)
      Transfer.HasMoment 2 P ∧ Transfer.HasMoment (5/2) P ∧
      0<B ∧ B^2=2*(∫ t,t^2 ∂P) ∧
      Tendsto (fun x=>(1-Passive.axis (s.law : Measure ℝ) x)/x) (𝓝[>] 0) (𝓝 B) ∧
      Tendsto (fun x=>(s.law : Measure ℝ).real (Set.Ioc 0 x)/x^2) (𝓝[>] 0) (𝓝 (B/(2*Real.pi))) ∧
      Tendsto (fun t=>t^2*(physicalLineLeast (μ g)).val t) atTop (𝓝 (B/Real.pi)) := by
  intro g
  obtain ⟨hI,hq,hqg,_,hAt,hAbove⟩ := original_canonical_strict_threshold_interval μ prior
  have hg : 1<g := hq.trans hqg
  have hCaps (r : ℝ) (hr : g≤r) : r∈PhysicalCapRates μ := by
    rw [hI]
    exact hr
  have h1 (r : ℝ) (hr : g≤r) : 1<r := hg.trans_le hr
  refine ⟨?_,?_⟩
  · intro r hr
    have hc := hCaps r hr.le
    obtain ⟨s,σ,_,_,_,d⟩ := original_capped_canonical_gap_integrated (prior r hc.1) (h1 r hr.le) hc.2
    exact ⟨s,d.strictly_stable (hAbove r hr)⟩
  · have hc := hCaps g le_rfl
    obtain ⟨s,σ,hm,hp,_,d⟩ := original_capped_canonical_gap_integrated (prior g hc.1) hg hc.2
    exact ⟨s,σ,hm,hp,d.critical hAt⟩

/-- Literal support statement for the same canonical local spin law.
Positivity of frequencies and absence of an elastic atom rule out all
support below the positive gap, not merely its open positive portion. -/
theorem original_strict_canonical_positive_support_edge
    (μ : ℝ→Measure PathP) [∀ r,IsProbabilityMeasure (μ r)] (prior : RateFamily μ)
    {r : ℝ} (hr : PhysicalCapThreshold μ<r) :
    ∃ s : PhysicalPicardSpectrum r (physicalLineLeast (μ r)).val,
      ∃ v : ℝ, 0<v ∧ (s.law : Measure ℝ).support ⊆ Ici v ∧
        Passive.ExpMoment (s.law : Measure ℝ) := by
  obtain ⟨hI,hq,hqg,_,_,hAbove⟩ := original_canonical_strict_threshold_interval μ prior
  have hc : r∈PhysicalCapRates μ := by rw [hI]; exact hr.le
  obtain ⟨s,_,_,_,_,d⟩ := original_capped_canonical_gap_integrated (prior r hc.1)
    ((hq.trans hqg).trans hr) hc.2
  obtain ⟨⟨v,hv,hvμ⟩,hExp⟩ := d.strictly_stable (hAbove r hr)
  refine ⟨s,v,hv,Measure.support_subset_of_isClosed isClosed_Ici ?_,hExp⟩
  filter_upwards [s.positive_of_integrable hc.2.1,measure_eq_zero_iff_ae_notMem.mp hvμ] with x hx hnx
  exact le_of_not_gt fun h=>hnx ⟨hx,h⟩

end SKCold
#print axioms SKCold.original_capped_canonical_gap_integrated
#print axioms SKCold.original_canonical_gap_integrated_entire_interval
#print axioms SKCold.original_strict_canonical_positive_support_edge
