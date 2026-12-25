import IUPrintedSharpCommonLaw742OriginalExperimentPullback

/-! Transport the two original universal assertions of §7.4.2.
Source and copy reductions run in opposite directions. -/

open InvariantsUniversality.Transport.JointOptimalLaws

namespace InvariantsUniversality.Transport.SharpCommonLaw742

noncomputable section

variable {A B Z W : Type*} [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSpace Z] [MeasurableSpace W]
variable {P : Setoid A} {D : Setoid B} {L : Setoid Z} {K : Setoid W}
variable {I : Type*}

theorem nonemptyLawCopyOfReduces (h : Chapter1.Reduces D.r P.r) :
    Nonempty (BorelRelCopy D P) := by
  obtain ⟨r,mr,hr⟩ := h
  exact ⟨⟨r,mr,fun x y => (hr x y).symm⟩⟩

section Separate
variable {Y : I → Type*} [∀ i, MeasurableSpace (Y i)] {H : ∀ i, Setoid (Y i)}

/-- Pull the entire system on P back to D, solve it there once and
restrict the common L-copy along the reduction of K to L. -/
theorem allOriginalSystemsHaveJointOptimum_of_reductions
    (src : Chapter1.Reduces D.r P.r) (copy : Chapter1.Reduces K.r L.r)
    (h : AllOriginalSystemsHaveJointOptimum Y H D L) :
    AllOriginalSystemsHaveJointOptimum Y H P K := by
  obtain ⟨r⟩ := nonemptyLawCopyOfReduces src
  obtain ⟨s⟩ := nonemptyLawCopyOfReduces copy
  intro f E c
  exact readOriginalJointOptimum r s E
    (h (pullOriginalObservation r f) (fun i => pullOriginalExperiment r (E i))
      (pullOriginalExperiment_fibreControls r f E c))

theorem allOriginalSystemsHaveJointOptimum_iff_of_bireductions
    (src : Chapter1.Reduces D.r P.r ∧ Chapter1.Reduces P.r D.r)
    (copy : Chapter1.Reduces L.r K.r ∧ Chapter1.Reduces K.r L.r) :
    AllOriginalSystemsHaveJointOptimum Y H D L ↔
      AllOriginalSystemsHaveJointOptimum Y H P K :=
  ⟨allOriginalSystemsHaveJointOptimum_of_reductions src.1 copy.2,
    allOriginalSystemsHaveJointOptimum_of_reductions src.2 copy.1⟩

end Separate

section Shared
variable {Y : Type*} [MeasurableSpace Y] {H : Setoid Y}

/-- The single observation commutes with pullback before it is repeated.
The family can still have different output spaces and feasible laws. -/
theorem pullOriginalObservation_repeatOneControl (r : BorelRelCopy D P)
    (f : Observation (fun _ : Unit => Y) (fun _ => H) P) :
    pullOriginalObservation r (repeatOneControl (I := I) H f) =
      repeatOneControl H (pullOriginalObservation r f) := rfl

theorem allOriginalSystemsHaveOneSharedOptimum_of_reductions
    (src : Chapter1.Reduces D.r P.r) (copy : Chapter1.Reduces K.r L.r)
    (h : AllOriginalSystemsHaveOneSharedOptimum D L H I) :
    AllOriginalSystemsHaveOneSharedOptimum P K H I := by
  obtain ⟨r⟩ := nonemptyLawCopyOfReduces src
  obtain ⟨s⟩ := nonemptyLawCopyOfReduces copy
  intro f E c
  have hc := pullOriginalExperiment_fibreControls r (repeatOneControl H f) E c
  rw [pullOriginalObservation_repeatOneControl] at hc
  exact readOriginalJointOptimum r s E
    (h (pullOriginalObservation r f) (fun i => pullOriginalExperiment r (E i)) hc)

theorem allOriginalSystemsHaveOneSharedOptimum_iff_of_bireductions
    (src : Chapter1.Reduces D.r P.r ∧ Chapter1.Reduces P.r D.r)
    (copy : Chapter1.Reduces L.r K.r ∧ Chapter1.Reduces K.r L.r) :
    AllOriginalSystemsHaveOneSharedOptimum D L H I ↔
      AllOriginalSystemsHaveOneSharedOptimum P K H I :=
  ⟨allOriginalSystemsHaveOneSharedOptimum_of_reductions src.1 copy.2,
    allOriginalSystemsHaveOneSharedOptimum_of_reductions src.2 copy.1⟩

end Shared
end

#print axioms nonemptyLawCopyOfReduces
#print axioms allOriginalSystemsHaveJointOptimum_of_reductions
#print axioms allOriginalSystemsHaveJointOptimum_iff_of_bireductions
#print axioms pullOriginalObservation_repeatOneControl
#print axioms allOriginalSystemsHaveOneSharedOptimum_of_reductions
#print axioms allOriginalSystemsHaveOneSharedOptimum_iff_of_bireductions

end InvariantsUniversality.Transport.SharpCommonLaw742
