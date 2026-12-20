module

public import SKR102FiniteSlabPartitionIdentity

@[expose] public section


noncomputable section
open MeasureTheory Filter Topology Set Micro WardSpectral
open scoped Topology RealInnerProductSpace
namespace SK
open SKPressureContact

/-- Literal finite partition input for generic phase selection. J N
enumerates the oscillator labels in the finite comparator (it may
include the fixed base bath). All limits stay in their physical order:
fixed b and mode i, small relative coupling change ε, increasing actual
volume n, and only inside each ε,n the finite-bath approximation N.
Endpoints require no operator certificate. -/
def R102OriginalGenericFinitePartitionInput {Γ β α : ℝ} {K : Kern} {hb : 0<β}
    (J : ℕ→Type*) (f : R102DensePresentGenericFamily (Γ:=Γ) hb K α) : Prop :=
  ∀ i b, ∀ h : b∈Ioo (0:ℝ) 1,
    ∀ᶠ ε : ℝ in 𝓝 0, ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      ∀ᵐ g ∂disorder n, ∃ s : R102OriginalSlabFrames n (J N) β b,
        R102OriginalFiniteSlabPartitionIdentity (Γ:=Γ) hb ⟨h.1.le,h.2.le⟩
          (f.finiteOther i N) (f.strength i) (f.freq i) ε g s

/-- Integrate each actual fixed-mode finite-volume bound first, then
remove only the finite bath cutoff. No disorder sets, error bounds or
eventual-ε/n thresholds are exchanged with the cutoff limit. -/
theorem r102_generic_actual_trace_of_finite_partition_identity
    {Γ β α : ℝ} {K : Kern} (hg : 0≤Γ) (hb : 0<β)
    (J : ℕ→Type*) (f : R102DensePresentGenericFamily (Γ:=Γ) hb K α)
    (cert : R102OriginalGenericFinitePartitionInput J f) :
    ∀ i,∀ b∈Icc (0:ℝ) 1,R102OriginalTwoSlabPressureBound Γ β hb
      (f.other i) (f.strength i) (f.freq i) b := by
  intro i b hb'
  apply r102_generic_original_two_slab_of_finite_complements hg hb f i b
  rcases hb'.1.eq_or_lt with h0 | h0
  · exact Eventually.of_forall fun ε=>Eventually.of_forall fun n=>Eventually.of_forall fun N=>
      (r102_slab_endpoint_excess hb n Γ (f.strength i) (f.freq i) ε b (f.finiteOther i N)
        (Or.inl h0.symm)).le
  rcases hb'.2.eq_or_lt with h1 | h1
  · exact Eventually.of_forall fun ε=>Eventually.of_forall fun n=>Eventually.of_forall fun N=>
      (r102_slab_endpoint_excess hb n Γ (f.strength i) (f.freq i) ε b (f.finiteOther i N)
        (Or.inr h1)).le
  have d := cert i b ⟨h0,h1⟩
  filter_upwards [d] with ε he
  filter_upwards [he] with n hn
  filter_upwards [hn] with N hN
  exact r102_original_finite_slab_excess_of_operator_identity
    hg hb hb' (f.finiteOther i N) hN

/-- Exact same-optimizer conclusion on the genuine fixed generic mark. -/
def R102OriginalGenericFixedPhaseOutput {Γ β : ℝ} (hb : 0<β) (T : Kern) : Prop :=
  ∃ Y∈optimizerSet β (physicalF Γ β) T,
    (∀ Z∈optimizerSet β (physicalF Γ β) T,Z=Y) ∧
    (∀ w,HasDerivAt (fun t:ℝ=>envelope β (physicalF Γ β) (T+t • probeMark hb w))
      (oscProbe β Y w) 0) ∧
    (∃ F : C(R102UnitCircle,ℝ), (∀ v,F (-v)=F v) ∧
      (fun v:ℝ×ℝ=>F ((v.2:R102UnitCircle)-(v.1:R102UnitCircle)))=ᵐ[clock2] Y) ∧
    (∀ r>0,∃ (δ C:ℝ) (B:∀ n,Set (Sample n)),0<δ ∧ 0<C ∧ SmallEvent disorder B ∧
      ∀ᶠ n in atTop,∀ g∉B n,(tiltedPathLaw Γ β T g).real
        {p | r≤‖Qblock β p-Y‖} ≤ C*Real.exp (-(n*δ))) ∧
    ∀ tests:ℕ→Kern,Tendsto (fun n i=>r102AnnealedPhaseMeanTest n Γ β (-(β^2/4))
      (shiftedMark (β^2/4) T Y) (tests i)) atTop (𝓝 (fun i=>inner ℝ (tests i) Y))

/-- Combined fixed-generic-mark receiver: synthesize a dense positive
generic family and reduce unique stationary optimizer/strong original
Gibbs concentration and corrected same-center means to the literal
three common-normalization partition identities. -/
theorem r102_original_fixed_generic_selection_of_finite_partition_identity
    {Γ β α : ℝ} (hg : 0≤Γ) (hb : 0<β) (K : Kern) (hα : 0<α) (J : ℕ→Type*) :
    ∃ f : R102DensePresentGenericFamily (Γ:=Γ) hb K α,
      R102OriginalGenericFinitePartitionInput J f →
      R102OriginalGenericFixedPhaseOutput (Γ:=Γ) hb (K+f.L) := by
  obtain ⟨f,hs⟩ := r102_original_fixed_generic_phase_selection hg hb K hα
  exact ⟨f,fun cert=>hs (r102_generic_actual_trace_of_finite_partition_identity hg hb J f cert)⟩

#print axioms r102_generic_actual_trace_of_finite_partition_identity
#print axioms r102_original_fixed_generic_selection_of_finite_partition_identity
end SK
