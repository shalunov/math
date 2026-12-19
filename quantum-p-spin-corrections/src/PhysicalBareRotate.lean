module

public import PhysicalRotateLaw
@[expose] public section

noncomputable section
open MeasureTheory Filter Finset
open scoped ENNReal
namespace Paper3.PhysicalGlue

/-- Rotation on the actual padded original one-site loop record, compensating by the prefix
    parity in its fair initial sign. Padding remains the original exact zero padding. -/
def rotateLoop (T r : ℝ) (ω : Loop) : Loop :=
  (value ω r,ω.2.1,fun j => if j<2*ω.2.1 then onCircle T r (ω.2.2 j) else 0)

theorem rotateLoop_meas (T r : ℝ) : Measurable (rotateLoop T r) := by
  apply Measurable.prodMk
  · exact measurable_value.comp (f := fun w : Loop => (w, r)) (measurable_id.prodMk measurable_const)
  apply Measurable.prodMk measurable_snd.fst
  apply measurable_pi_iff.mpr
  intro j
  exact Measurable.ite (measurableSet_lt measurable_const (measurable_const.mul measurable_snd.fst))
    ((circle_clock_meas T r).comp ((measurable_pi_apply j).comp measurable_snd.snd)) measurable_const

def prefixBit (k : ℕ) (r : ℝ) (u : Fin (2*k) → ℝ) : Bool :=
  decide ((∑ j, if u j ≤ r then (1:ℕ) else 0) %2 = 1)

theorem value_encode_formula (k : ℕ) (b : Bool) (u : Fin (2*k) → ℝ) (r : ℝ) :
    value (encode k b u) r = xor b (prefixBit k r u) := by
  have he : (∑ j ∈ range (2*k), if (encode k b u).2.2 j ≤ r then (1:ℕ) else 0) = 
      ∑ j : Fin (2*k), if u j ≤ r then (1:ℕ) else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro j _
    simp [encode,j.isLt]
  change xor b (decide ((∑ j ∈ range (2*k), if (encode k b u).2.2 j ≤ r then (1:ℕ) else 0)%2=1)) =
    xor b (prefixBit k r u)
  rw [he]
  rfl

theorem rotateLoop_encode (T r : ℝ) (k : ℕ) (b : Bool) (u : Fin (2*k) → ℝ) :
    rotateLoop T r (encode k b u) =
       encode k (xor b (prefixBit k r u)) (rotateClocks T r u) := by
  unfold rotateLoop
  congr 1
  · exact value_encode_formula k b u r
  · apply Prod.ext
    · rfl
    · funext j
      by_cases hj : j < 2*k <;> simp [encode,hj,rotateClocks]

theorem fair_pair_integral (T r : ℝ) (k : ℕ) {F : Loop → ℝ≥0∞} (hF : Measurable F)
    (hr : 0 ≤ r) (hrt : r ≤ T) :
    (∫⁻ u, F (rotateLoop T r (encode k false u)) ∂cube T k) +
    (∫⁻ u, F (rotateLoop T r (encode k true u)) ∂cube T k) =
    (∫⁻ u, F (encode k false u) ∂cube T k) +
    (∫⁻ u, F (encode k true u) ∂cube T k) := by
  have hleft : Measurable (fun u => F (rotateLoop T r (encode k false u))) :=
    (hF.comp (rotateLoop_meas T r)).comp (encode_meas k false)
  have hright : Measurable (fun u => F (encode k false u)) := hF.comp (encode_meas k false)
  rw [← lintegral_add_left hleft,← lintegral_add_left hright]
  have he (u : Fin (2*k) → ℝ) :
      F (rotateLoop T r (encode k false u)) + F (rotateLoop T r (encode k true u)) =
      F (encode k false (rotateClocks T r u)) + F (encode k true (rotateClocks T r u)) := by
    rw [rotateLoop_encode,rotateLoop_encode]
    cases hb : prefixBit k r u <;> simp [hb,add_comm]
  simp only [Pi.add_apply,he]
  have hp : MeasurePreserving (rotateClocks T r : (Fin (2*k) → ℝ) → _) (cube T k) (cube T k) :=
    rotate_rect_preserves hr hrt
  exact hp.lintegral_comp ((hF.comp (encode_meas k false)).add (hF.comp (encode_meas k true)))

theorem rotate_bare_preserves {T r Γ : ℝ} (hr : 0 ≤ r) (hrt : r ≤ T) :
    MeasurePreserving (rotateLoop T r) (bare T Γ) (bare T Γ) := by
  refine ⟨rotateLoop_meas T r,?_⟩
  ext s hs
  rw [Measure.map_apply (rotateLoop_meas T r) hs]
  unfold bare
  rw [Measure.sum_apply _ (hs.preimage (rotateLoop_meas T r)),Measure.sum_apply _ hs]
  apply tsum_congr
  intro k
  simp only [Measure.smul_apply,Measure.add_apply,smul_eq_mul,
    Measure.map_apply (encode_meas _ _) (hs.preimage (rotateLoop_meas T r)),Measure.map_apply (encode_meas _ _) hs]
  congr 1
  let F := s.indicator fun _ : Loop => (1:ℝ≥0∞)
  have hF : Measurable F := measurable_const.indicator hs
  have hh := fair_pair_integral T r k hF hr hrt
  have h (f : (Fin (2*k) → ℝ) → Loop) (hf : Measurable f) :
      (∫⁻ u, F (f u) ∂cube T k) = cube T k (f ⁻¹' s) := by
    have he : (fun u => F (f u)) = (f ⁻¹' s).indicator (fun _ => (1:ℝ≥0∞)) := by rfl
    rw [he,lintegral_indicator_const (hs.preimage hf),one_mul]
  have h₁ (b : Bool) :
      (∫⁻ u, F (rotateLoop T r (encode k b u)) ∂cube T k) =
        cube T k (encode k b ⁻¹' rotateLoop T r ⁻¹' s) :=
    h (rotateLoop T r ∘ encode k b) ((rotateLoop_meas T r).comp (encode_meas _ _))
  have h₂ (b : Bool) : (∫⁻ u, F (encode k b u) ∂cube T k) = cube T k (encode k b ⁻¹' s) :=
    h (encode k b) (encode_meas _ _)
  simpa only [h₁,h₂] using hh

theorem rotate_bareN_preserves (n : ℕ) {T r Γ : ℝ} (hr : 0 ≤ r) (hrt : r ≤ T) (hΓ : 0 ≤ Γ) :
    MeasurePreserving (fun ω : Paths n => fun i => rotateLoop T r (ω i)) (bareN n T Γ) (bareN n T Γ) := by
  have hT := hr.trans hrt
  haveI : IsFiniteMeasure (bare T Γ) := ⟨by rw [bare_mass hT hΓ]; exact ENNReal.ofReal_lt_top⟩
  exact measurePreserving_pi (fun _ => bare T Γ) (fun _ => bare T Γ) (fun _ => rotate_bare_preserves hr hrt)

#print axioms rotateLoop_encode
#print axioms rotate_bare_preserves
#print axioms rotate_bareN_preserves
end Paper3.PhysicalGlue

