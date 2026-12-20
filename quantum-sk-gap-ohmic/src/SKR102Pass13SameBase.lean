module
public import SKR102OriginalSameBasePressure
public import SKRJoint
public import SKEndpointRate

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
namespace SK
open SKPressureContact ScalarCascade

/-- At a fixed genuine Pass13 attached optimizer, exact base Wick contact
is equivalent to the existence of ONE admissible zero-top scalar
minimizer. There is no universal choice across minimizing laws and no
substitution of a distinct trial diagonal. -/
theorem pass13_actual_base_contact_iff_one_zero_top
    {Γ β : ℝ} {hg : 0≤Γ} {hb : 0<β} {N : ℕ→ℕ}
    {ρ : ProbabilityMeasure CloneRetained} {x : CloneRetained} {j : ℕ}
    {w : GridSpace β} (hAt : physicalAt hg hb N ρ x j w) :
    let D := x.1 (j,j)
    let X := shiftedMark (β^2/4) 0 D
    (D∈optimizerSet β (physicalF Γ β) 0 ∧
      ringFree Γ β (ringField β 1 D)≤physicalF Γ β (ringField β 1 D)) ↔
      ∃ (α : Measure ↥Band), IsProbabilityMeasure α ∧ ∃ z : ↥Band,
        AdmissibleTop hb D α z ∧ z.val=0 ∧
          continuumPrice Γ β X α=physicalF Γ β X := by
  let D := x.1 (j,j)
  let X := shiftedMark (β^2/4) 0 D
  change (D∈optimizerSet β (physicalF Γ β) 0 ∧
      ringFree Γ β (ringField β 1 D)≤physicalF Γ β (ringField β 1 D)) ↔
      ∃ (α : Measure ↥Band), IsProbabilityMeasure α ∧ ∃ z : ↥Band,
        AdmissibleTop hb D α z ∧ z.val=0 ∧ continuumPrice Γ β X α=physicalF Γ β X
  have hD : D∈optimizerSet β (physicalF Γ β) 0 := hAt.2.1.2.2.1
  constructor
  · rintro ⟨_,hTouch⟩
    let α := Measure.dirac zeroEdge
    have hp : IsProbabilityMeasure α := by dsimp [α]; infer_instance
    have hZ := zero_admissible hb
    refine ⟨α,hp,zeroEdge,⟨hZ.1,hZ.2.1,?_⟩,rfl,?_⟩
    · simpa only [show zeroEdge.val=0 from rfl,zero_smul,sub_zero] using
        (contact_positive hg hb hD)
    · dsimp only [α]
      rw [zero_continuum_price hg hb,show X=ringField β 1 D from original_zero_shifted_mark β D]
      exact le_antisymm hTouch (contact_ring_upper hg hb _)
  · rintro ⟨α,hα,z,hTop,hZero,hVal⟩
    let _ : IsProbabilityMeasure α := hα
    exact original_base_gate_of_one_contact_minimizer_at_zero hg hb hD hTop hZero hVal

/-- Literal same-D consumer for the base two fields of the signed-step
selection interface. The unproved inputs are advertised precisely:
a genuinely sampled same-center identification, and one actual scalar
zero-top contact inside that very attachment. -/
theorem pass13_same_D_base_of_one_zero_top
    {Γ β : ℝ} {hg : 0≤Γ} {hb : 0<β} {N : ℕ→ℕ}
    {ρ : ProbabilityMeasure CloneRetained} {x : CloneRetained} {j : ℕ}
    {w : GridSpace β} {D : Kern} (hAt : physicalAt hg hb N ρ x j w)
    (hSame : x.1 (j,j)=D)
    (hZero : ∃ (α : Measure ↥Band), IsProbabilityMeasure α ∧ ∃ z : ↥Band,
      AdmissibleTop hb (x.1 (j,j)) α z ∧ z.val=0 ∧
        continuumPrice Γ β (shiftedMark (β^2/4) 0 (x.1 (j,j))) α=
          physicalF Γ β (shiftedMark (β^2/4) 0 (x.1 (j,j)))) :
    D∈optimizerSet β (physicalF Γ β) 0 ∧
      ringFree Γ β (ringField β 1 D)≤physicalF Γ β (ringField β 1 D) := by
  simpa only [hSame] using (pass13_actual_base_contact_iff_one_zero_top hAt).mpr hZero

end SK
end
end

#print axioms SK.pass13_actual_base_contact_iff_one_zero_top
#print axioms SK.pass13_same_D_base_of_one_zero_top
