module
public import SKColdPhysicalMinimal
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked
open scoped Classical ENNReal
namespace SKCold

/-- Literal spectral stock of one physical line iterate. The frequency
law has unit mass, nonnegative support and the actual Ward moment bound.
An atom at zero is not forbidden here: the integral cap excludes it later.
The lag is the actual covariance, not a truncated resolvent. -/
structure PhysicalPicardSpectrum (Γ : ℝ) (C : ℝ→ℝ) where
  law : ProbabilityMeasure ℝ
  nonneg : ∀ᵐ w ∂(law : Measure ℝ), 0≤w
  ward : (∫⁻ w, ENNReal.ofReal (w^2) ∂(law : Measure ℝ))≤ENNReal.ofReal (4*Γ^2)
  lag : ∀ t,C t=Passive.line (law : Measure ℝ) t

/-- Cold-input lower approximations are transported through the same
literal original containing-window free-line update. No spectral
representation, continuity, or tail hypothesis is needed on its output.
The input comparison is pointwise, not convergence in a chosen bath norm. -/
theorem physicalFreeLineUpdate_tendsto_of_lower_bath
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ : ℝ}
    (prior : RateP Γ μ) (hΓ : 0<Γ) (K : ColdIterBath) (J : ℕ→ColdIterBath)
    (hJn : ∀ n x,0≤(J n).val x)
    (hJK : ∀ n x,(J n).val x≤K.val x)
    (hLim : ∀ x, Tendsto (fun n=>(J n).val x) atTop (𝓝 (K.val x))) (t : ℝ) :
    Tendsto (fun n => (physicalFreeLineUpdate μ (J n)).val t) atTop
      (𝓝 ((physicalFreeLineUpdate μ K).val t)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨T,hT,hLo⟩ := freeLineUpdate_has_window (μ:=μ) K t (half_pos hε)
  let W := freeResponse μ T K.val (fun y=>signP y 0*signP y t)
  let Wn (n : ℕ) := freeResponse μ T (J n).val (fun y=>signP y 0*signP y t)
  have hW : Tendsto Wn atTop (𝓝 W) :=
    freeResponse_limit (μ:=μ) (B:=1) (M:=1)
      (fun n=>(J n).property.1) K.property.1 (fun n=>(J n).property.2) K.property.2
      hLim T ((signCoordP 0).mul (signCoordP t)) (fun y=>by
        rw [abs_mul,signUnitP,signUnitP,one_mul])
  have hE : ∀ᶠ n in atTop,W-ε/2<Wn n :=
    hW (lt_mem_nhds (show W-ε/2<W by linarith))
  filter_upwards [hE] with n hn
  have hUp := physicalFreeLineUpdate_mono prior hΓ (hJn n) (hJK n) t
  have hB : BddAbove (range fun d : ℕ=>containedFreeWindowResponse μ (J n) d t) := by
    refine ⟨1,?_⟩
    rintro x ⟨d,rfl⟩
    exact (abs_le.mp (containedFreeWindowResponse_abs (J n) d t)).2
  have hBelow : Wn n≤(physicalFreeLineUpdate μ (J n)).val t := by
    have h : containedFreeWindowResponse μ (J n) T t≤(physicalFreeLineUpdate μ (J n)).val t :=
      le_ciSup hB T
    simpa only [Wn,containedFreeWindowResponse,if_pos hT] using h
  change (physicalFreeLineUpdate μ K).val t-ε/2<W at hLo
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hUp)]
  linarith only [hLo,hn,hBelow]

end SKCold
end
#print axioms SKCold.physicalFreeLineUpdate_tendsto_of_lower_bath
