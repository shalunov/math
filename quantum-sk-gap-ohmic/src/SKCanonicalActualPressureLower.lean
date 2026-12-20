module
public import SKContactCeiling

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

/-- Test the exact thermodynamic unmarked pressure envelope with any
    chosen physical mark. Optimizer membership and a corrected pressure
    derivative are not required for this direction. -/
theorem actual_amp_one_lower_of_ring_touch {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β) (D : Kern)
    (h : ringFree Γ β (ringField β 1 D) ≤ physicalF Γ β (ringField β 1 D)) :
    ringFree Γ β (ringField β 1 D)-circleScale β 1*‖D‖^2 ≤ ampLimit Γ β 1 := by
  have p := marked_pressure_limit hg hb (physicalF_exact hg hb) 0
  change Tendsto (fun n=>ampPress n Γ β 1) atTop (𝓝 (envelope β (physicalF Γ β) 0)) at p
  have eq : ampLimit Γ β 1=envelope β (physicalF Γ β) 0 :=
    tendsto_nhds_unique (amp_converges hg hb one_pos) p
  have he : contactValue β (physicalF Γ β) 0 D ≤ envelope β (physicalF Γ β) 0 :=
    le_ciSup (contact_bdd hg hb (physicalF_exact hg hb) 0) D
  have hc : contactValue β (physicalF Γ β) 0 D =
      physicalF Γ β (ringField β 1 D)-circleScale β 1*‖D‖^2 := by
    simp [contactValue,shiftedMark,ringField,circleScale]
  rw [hc,← eq] at he
  exact (sub_le_sub_right h _).trans he

end SK
end
end
#print axioms SK.actual_amp_one_lower_of_ring_touch
