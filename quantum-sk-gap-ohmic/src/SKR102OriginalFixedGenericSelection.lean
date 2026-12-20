module

public import SKR102SameCenterFullSequence
public import SKR102OriginalMarkedContinuousOptimizer

@[expose] public section


noncomputable section
open MeasureTheory Filter Topology Set Micro WardSpectral
open scoped Topology RealInnerProductSpace
namespace SK
open SKPressureContact

/-- Ch6 l.151 at the fixed generic oscillator mark and the original physical
 pressure. A single genuine maximizing dyad is obtained in both ensembles:
 the exact original marked Gibbs law concentrates in Hilbert norm there, and
 the exact corrected Gibbs means at the corresponding shifted mark converge
 to it along the full volume sequence for each countable family of tests.
 The sole unstated-by-the-model analytic input is displayed: the finite
 trace inequality for every actually present oscillator and interval. -/
theorem r102_original_fixed_generic_phase_selection {Γ β ε : ℝ} (hg : 0≤Γ) (hb : 0<β)
    (K : Kern) (he : 0<ε) :
    ∃ f : R102DensePresentGenericFamily (Γ:=Γ) hb K ε,
      (∀ i,∀ b∈Icc (0:ℝ) 1,R102OriginalTwoSlabPressureBound Γ β hb
        (f.other i) (f.strength i) (f.freq i) b) →
      ∃ Y∈optimizerSet β (physicalF Γ β) (K+f.L),
       (∀ Z∈optimizerSet β (physicalF Γ β) (K+f.L),Z=Y) ∧
       (∀ w, HasDerivAt (fun t:ℝ=>envelope β (physicalF Γ β) (K+f.L+t • probeMark hb w))
         (oscProbe β Y w) 0) ∧
       (∃ F : C(R102UnitCircle,ℝ), (∀ v,F (-v)=F v) ∧
         (fun v:ℝ×ℝ=>F ((v.2:R102UnitCircle)-(v.1:R102UnitCircle)))=ᵐ[clock2] Y) ∧
       (∀ r>0,∃ (δ C:ℝ) (B:∀ n,Set (Sample n)),0<δ ∧ 0<C ∧ SmallEvent disorder B ∧
         ∀ᶠ n in atTop,∀ g∉B n,(tiltedPathLaw Γ β (K+f.L) g).real
           {p | r≤‖Qblock β p-Y‖} ≤ C*Real.exp (-(n*δ))) ∧
       ∀ tests:ℕ→Kern,Tendsto (fun n i=>r102AnnealedPhaseMeanTest n Γ β (-(β^2/4))
         (shiftedMark (β^2/4) (K+f.L) Y) (tests i)) atTop (𝓝 (fun i=>inner ℝ (tests i) Y)) := by
  obtain ⟨f⟩ := r102_dense_present_generic_family hg hb K he
  refine ⟨f,?_⟩
  intro tr
  let m := f.withTrace tr
  have rep : R102FixedGenericActualRepresentatives Γ β (K+f.L) :=
    fun _ y=>r102_original_genuine_marked_optimizer_continuous_torus hg hb y
  obtain ⟨Y,y,unique,conc⟩ := r102_fixed_generic_actual_full_dyad_concentration hg hb f.common m rep
  exact ⟨Y,y,unique,common_derivative hg hb (physicalF_exact hg hb) f.common y,
    r102_fixed_generic_even_representative hg hb f.common m rep y,conc,
    r102_same_center_corrected_countable_join hg hb y⟩

#print axioms r102_original_fixed_generic_phase_selection
end SK
