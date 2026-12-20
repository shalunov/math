module

public import SKFockOneRootPhysicalForce

@[expose] public section


noncomputable section

namespace SK.PhysicalRenewal.Mehl

open Filter MeasureTheory Set Finset Marked ProbabilityTheory
open scoped BigOperators NNReal ENNReal

variable {J : Type*} [Fintype J]

/-- On the literal original absolute ordered spin calendar, the true
collective Cartesian force has the Gaussian mean in Marked's sign
convention and the actual periodic bath variance. This equality is of
normalized measures, so it accepts any bounded exterior mark and the
true clipped cubic in particular. -/
theorem actual_source_calendar_collective_force_gaussian {Ω : J→ℝ}
    (hΩ : ∀ j,0<Ω j) (g : J→ℝ) {n : ℕ} {β : ℝ} (hβ : 0<β)
    (s : Bool) (a : Fin n→ℝ) (ha : a∈strictAbsoluteCalendar n β) :
    let d := absoluteCalendarGaps n β a
    let c := actualCalendarForceCoefficient Ω g
    let f := actualSignedCalendarDrive Ω g (fun i=>physicalSpinSign (spinAfter s i))
    let P := volume.withDensity (fun x : J→Fin (n+1)→ℝ=>ENNReal.ofReal
      (∏ j,actualNormalizedCalendarWeight (Ω j) d (f j) (x j)))
    let k := originalFoldedBath Ω g β
    P.map (physicalCalendarRootForce c 0) = gaussianReal
      (originalSourceLinearForce β k (physicalAbsoluteClockPath s a)) (Real.toNNReal (k 0)) := by
  intro d c f P k
  have hd : ∀ i,0<d i := absoluteCalendarGaps_pos n hβ ha
  have hclock : (∑ i,d i)=β := absoluteCalendarGaps_total n β a
  have hP : P=Measure.pi (fun j=>cubicEndpointLaw (Ω j) d (f j)) :=
    (actual_calendar_modes_product_density hΩ d hd f).symm
  rw [hP,physical_calendar_collective_gaussian hΩ d hd f c]
  have hμ : physicalCalendarCollectiveMean Ω d f c 0 =
      originalSourceLinearForce β k (physicalAbsoluteClockPath s a) := by
    rw [show f=actualSignedCalendarDrive Ω g (fun i=>physicalSpinSign (spinAfter s i)) by rfl,
      show c=actualCalendarForceCoefficient Ω g by rfl,
      actual_calendar_collective_mean_exact hΩ g d hd,
      actual_calendar_root_field_matches_source hΩ g hβ s a ha,neg_neg]
  have hv : physicalCalendarCollectiveVariance Ω d c=k 0 := by
    rw [show c=actualCalendarForceCoefficient Ω g by rfl,actual_calendar_collective_variance_exact hΩ g d hd,hclock]
    rfl
  rw [hμ,hv]

/-- Physical single Z is minus the common source sign. This separate
identity is essential for the cubic mark; a two-spin trace alone would
not resolve the sign. -/
theorem actual_source_calendar_root_Z_sign {n : ℕ} {β : ℝ}
    (s : Bool) (a : Fin n→ℝ) (ha : a∈strictAbsoluteCalendar n β) :
    physicalSpinSign s= -signP (physicalAbsoluteClockPath s a) 0 := by
  change physicalSpinSign s= -Marked.sg (bitP (physicalAbsoluteClockPath s a) 0)
  rw [physicalAbsoluteClockPath_initial s a ha,original_physical_sign_eq_neg_source]

end SK.PhysicalRenewal.Mehl

#print axioms SK.PhysicalRenewal.Mehl.actual_source_calendar_collective_force_gaussian
#print axioms SK.PhysicalRenewal.Mehl.actual_source_calendar_root_Z_sign
