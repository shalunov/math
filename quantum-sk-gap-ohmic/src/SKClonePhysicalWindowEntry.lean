module
public import SKCloneActualMixedPins
public import SKClonePanelHilbertWindows

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral
open scoped ENNReal NNReal Classical
namespace SK

def cloneWindowScale (β : ℝ) (x : ℝ×ℝ) : ℝ×ℝ := (β*x.1,β*x.2)

theorem cloneWindowScale_meas (β : ℝ) : Measurable (cloneWindowScale β) := by
  unfold cloneWindowScale; fun_prop

theorem cloneWindowMeasure_ae {A : Set (ℝ×ℝ)} (hA : MeasurableSet A) :
    ∀ᵐ x ∂cloneWindowMeasure A,x∈A :=
  Measure.ae_smul_measure (ae_restrict_of_forall_mem hA (fun _ hx=>hx)) _

/-- A same-law exact physical rectangular aperture becomes a
    proper panel entry after rescaling each time by β. Its Hilbert
    vector is normalized once on the fixed unit clock, including
    one-sided endpoint apertures. -/
def cloneHilbertWindowEntry {R : Type*} (r₁ r₂ : R) {β a b c e t s : ℝ}
    (ht : t∈Icc a b) (hs : s∈Icc c e)
    {A : Set (ℝ×ℝ)} (hA : MeasurableSet A) (hm : 0<clock2.real A)
    (hwin : ∀ x∈A,β*x.1∈Icc a b ∧ β*x.2∈Icc c e) : ClonePinEntry R where
  r₁ := r₁
  r₂ := r₂
  a := a
  b := b
  c := c
  e := e
  t := t
  s := s
  left_mem := ht
  right_mem := hs
  κ := (cloneWindowMeasure A).map (cloneWindowScale β)
  κ_probability := by
    have := cloneWindowMeasure_probability hm
    exact ((Measure.isProbabilityMeasure_map_iff (cloneWindowScale_meas β).aemeasurable).2 inferInstance)
  κ_support := by
    have hMeas : MeasurableSet {x : ℝ×ℝ|x.1∈Icc a b ∧ x.2∈Icc c e} := by
      change MeasurableSet (Prod.fst ⁻¹' Icc a b ∩ Prod.snd ⁻¹' Icc c e)
      exact (measurableSet_Icc.preimage measurable_fst).inter (measurableSet_Icc.preimage measurable_snd)
    exact (ae_map_iff (μ:=cloneWindowMeasure A) (cloneWindowScale_meas β).aemeasurable hMeas).2
      ((cloneWindowMeasure_ae hA).mono (fun x hx=>hwin x hx))

theorem clone_physical_window_hilbert {n : ℕ} {R : Type*} (r₁ r₂ : R)
    {β a b c e t s : ℝ}
    (ht : t∈Icc a b) (hs : s∈Icc c e)
    {A : Set (ℝ×ℝ)} (hA : MeasurableSet A) (hm : 0<clock2.real A)
    (hwin : ∀ x∈A,β*x.1∈Icc a b ∧ β*x.2∈Icc c e) (p : R→History n) :
    clonePanelSmooth (cloneHilbertWindowEntry r₁ r₂ ht hs hA hm hwin) p =
      inner ℝ (cloneWindowKern hA) (Rblock β (p r₁) (p r₂)) := by
  unfold clonePanelSmooth cloneHilbertWindowEntry
  rw [integral_map (cloneWindowScale_meas β).aemeasurable
    (cross_meas 1 (p r₁) (p r₂)).aestronglyMeasurable,clone_hilbert_window_exact]
  simp only [crossQ,cloneWindowScale,one_mul]

theorem clone_marked_zero_exact {Γ β : ℝ} (hΓ : 0≤Γ) (hβ : 0<β) (g : Sample n) :
    clonePanelMarked Γ β 0 0 g = gibbsLoops (energy g) Γ β := by
  have := gibbs_probability (energy g) hΓ hβ.le
  rw [clone_panel_marked_exact hΓ hβ]
  simp [clonePanelCorrection,markTerm,expoZ,withDensity_const]


end SK
end
end
#print axioms SK.clone_physical_window_hilbert
#print axioms SK.clone_marked_zero_exact
