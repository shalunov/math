module
public import SKRingRescale

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ : ℝ}
variable {K D : Kern} {δ ε : ℝ}

open SKPressureContact

def ringField (β t : ℝ) (D : Kern) := (2*circleScale β t) • D
def ampCenters (Γ β t : ℝ) := optimizerSet (t*β) (physicalF (Γ/t) (t*β)) 0

theorem amp_contact (hg : 0 ≤ Γ) (hb : 0 < β) {t : ℝ} (ht : 0 < t)
    (d : D ∈ ampCenters Γ β t) :
    ampLimit Γ β t =
      physicalF (Γ/t) (t*β) (ringField β t D) - circleScale β t * ‖D‖^2 := by
  have a := (marked_pressure_contact (div_nonneg hg ht.le) (mul_pos ht hb) 0).2.1
  simp_rw [← amp_rescale hg hb ht] at a
  have e := tendsto_nhds_unique (amp_converges hg hb ht) a
  change contactValue _ _ _ _ = _ at d
  rw [e,← d,contactValue,shiftedMark,zero_add,
    show (t*β)^2/4 = circleScale β t by unfold circleScale;ring]
  rfl

theorem amplitude_upper (hg : 0 ≤ Γ) (hb : 0 < β) {t : ℝ} (ht : 0 < t)
    (d : D ∈ ampCenters Γ β t) :
    ampLimit Γ β t ≤ ringFree Γ β (ringField β t D) - circleScale β t * ‖D‖^2 := by
  rw [amp_contact hg hb ht d,← ring_scale hg hb ht]
  exact sub_le_sub (contact_ring_upper (div_nonneg hg ht.le) (mul_pos ht hb) _) le_rfl

theorem amp_attains_upper (hg : 0 ≤ Γ) (hb : 0 < β) {t : ℝ} (ht : 0 < t) :
    ∃ D ∈ ampCenters Γ β t, ampLimit Γ β t ≤
      ringFree Γ β (ringField β t D) - circleScale β t * ‖D‖^2 := by
  have a := div_nonneg hg ht.le
  have b := mul_pos ht hb
  obtain ⟨D,d⟩ := all_marks_attain a b (physicalF_exact a b) 0
  exact ⟨D,d,amplitude_upper hg hb ht d⟩

theorem amp_one (hg : 0 ≤ Γ) (hb : 0 < β)
    (d : D ∈ optimizerSet β (physicalF Γ β) 0) :
    ampLimit Γ β 1 = physicalF Γ β (ringField β 1 D) - circleScale β 1 * ‖D‖^2 := by
  have x : D ∈ ampCenters Γ β 1 := by simpa only [ampCenters,one_mul,div_one] using d
  simpa only [one_mul,div_one] using amp_contact hg hb one_pos x

theorem base_tangent (hg : 0 ≤ Γ) (hb : 0 < β)
    (d : D ∈ optimizerSet β (physicalF Γ β) 0) (Y : Kern) :
    inner ℝ (Y-ringField β 1 D) D ≤ physicalF Γ β Y - physicalF Γ β (ringField β 1 D) := by
  obtain ⟨_,_,_,_,_,iffd,h,_⟩ := marked_pressure_contact hg hb 0
  obtain ⟨z,rfl,l⟩ := (iffd D).mp d
  have a := (h z l).2.2.1
  have b : inner ℝ Y z.val - physicalF Γ β Y ≤ conj (physicalF Γ β) z :=
    le_csSup z.property (Set.mem_range_self Y)
  rw [show ringField β 1 z.val = shiftedMark (β^2/4) 0 z.val by
    simp [ringField,shiftedMark,circleScale],inner_sub_left]
  linarith

-- REPORTS
end SK
end
end
#check SK.amp_contact
#print axioms SK.amp_contact
#check SK.amplitude_upper
#print axioms SK.amplitude_upper
#check SK.amp_attains_upper
#print axioms SK.amp_attains_upper
#check SK.amp_one
#print axioms SK.amp_one
#check SK.base_tangent
#print axioms SK.base_tangent
