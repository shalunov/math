module

public import SKR102OriginalModulatedOscillator

@[expose] public section


noncomputable section
open MeasureTheory Set Filter Micro WardSpectral
open scoped Topology RealInnerProductSpace
namespace SK
open SKPressureContact

/-- Only the finite normalized original trace inequality is an input.
Known marked pressure limits push it to the same generic optimizer;
there is no assumption on a derivative in the modulated direction. -/
theorem r102_modulated_original_finite_trace_to_contact_pairing_zero
    {ι : Type*} [Fintype ι] {Γ β a w : ℝ} (hg : 0≤Γ) (hb : 0<β)
    {B Y : Kern} {f : ℝ→ℝ} (tf : Tame f)
    (hGen : CommonProbes β (physicalF Γ β) (B+a • probeMark hb w))
    (opt : Y∈optimizerSet β (physicalF Γ β) (B+a • probeMark hb w))
    (μ x : ι→ℝ) (hmean : ∑ i,μ i*x i=0)
    (hFiniteTrace : ∀ᶠ ε : ℝ in 𝓝 0, ∀ᶠ n in atTop,
      physicalPressure n Γ β (B+r102OscModMark hb a w ε f tf)-
        physicalPressure n Γ β (B+a • probeMark hb w) ≤
      ∑ i,μ i*
        (physicalPressure n Γ β
          (B+a • probeMark hb w+r102StaticOscModOffset a (x i) ε • probeMark hb w)-
          physicalPressure n Γ β (B+a • probeMark hb w))) :
    inner ℝ Y (r102OscModLinear hb a w f tf)=0 := by
  apply r102_modulated_contact_pairing_zero hg hb tf hGen opt μ x hmean
  filter_upwards [hFiniteTrace] with ε hε
  let J := B+a • probeMark hb w
  let Jm := B+r102OscModMark hb a w ε f tf
  let Js := fun i=>J+r102StaticOscModOffset a (x i) ε • probeMark hb w
  let P := envelope β (physicalF Γ β)
  have lm (W : Kern) : Tendsto (fun n=>physicalPressure n Γ β W) atTop (𝓝 (P W)) :=
    marked_pressure_limit hg hb (physicalF_exact hg hb) W
  have lo := (lm Jm).sub (lm J)
  have hi (i : ι) : Tendsto (fun n=>μ i*(physicalPressure n Γ β (Js i)-physicalPressure n Γ β J))
      atTop (𝓝 (μ i*(P (Js i)-P J))) := ((lm (Js i)).sub (lm J)).const_mul _
  exact le_of_tendsto_of_tendsto lo (tendsto_finsetSum Finset.univ (fun i _=>hi i)) hε

#print axioms SK.r102_modulated_original_finite_trace_to_contact_pairing_zero
end SK

