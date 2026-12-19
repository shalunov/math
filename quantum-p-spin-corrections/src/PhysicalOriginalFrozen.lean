module

public import PhysicalRotationHits
@[expose] public section

noncomputable section
set_option linter.style.haveILetI false
open MeasureTheory Filter
open scoped ENNReal
namespace Paper3.OpenGlue
open Paper3.PhysicalGlue Paper3.Cut Paper3.Labels
variable {n : ℕ}

def frozenEta (M : ℕ) (e : ℝ) : ℝ := Real.sqrt ((M:ℝ)*e)+Real.sqrt (Real.sqrt e)

theorem actual_original_half_rotations (hn : 0<n) (p m : ℕ) {δ : ℝ} (hδ : 0<δ)
    (ω : Paths n) {e α : ℝ} (he : 0<e)
    (hehalf : ((m+1:ℕ):ℝ)*Real.sqrt e≤1/2)
    (hω : ∀ i, ValidPackedClock (((m:ℝ)+1)*δ) (ω i))
    (hG : ω ∈ warmFeatureCrop p (((m:ℝ)+1)*δ) α e) :
    1 ≤ 2 * (rotationProb (((m:ℝ)+1)*δ))
      {r | rotateTogether (((m:ℝ)+1)*δ) r ω ∈ frozenManyEvent p δ α (frozenEta (m+1) e) m} := by
  let T := ((m:ℝ)+1)*δ
  have hT : 0<T := by dsimp [T]; positivity
  have hT' : T=((m+1:ℕ):ℝ)*δ := by simp [T]
  let μ := rotationProb T
  haveI : IsProbabilityMeasure μ := rotationProb_probability hT
  let A : Set ℝ := {r | ∀ j : Fin (m+1),
      ‖FrozenUpper.physical_feature p (state ω (sampleCut T δ j.val r)) -
        bareFeatureMean p T ω‖ ≤ Real.sqrt (Real.sqrt e)}
  let B : Set ℝ := {r | rotateTogether T r ω ∈ frozenManyEvent p δ α (frozenEta (m+1) e) m}
  have hAlower : 1-((m+1:ℕ):ℝ)*Real.sqrt e ≤ μ.real A := by
    have h := physical_good_cut_probability hn p (m+1) (by omega) hδ ω he
      (by rw [← hT']; exact hG.2)
    rw [← hT'] at h
    exact h
  let q : Profile n := fun i => (ω i).2.1
  let x : Spin n := fun i => (ω i).1
  let w := rawSlots q ω
  have hp : pack x q (nest q w)=ω := reconstruct_clock hω
  have hw (a : Slots q) : w a ∈ Set.Ioc 0 T :=
    (hω a.1).1 a.2.val a.2.isLt
  have hab : A ≤ᵐ[μ] B := by
    filter_upwards [rotationProb_support T,rotation_avoids_piecewise_cut T δ (m+1) w] with r hr hno
    intro hA
    have ha : (activeCount (twice q):ℝ)≤(n:ℝ)*α := by
      rw [← active_pack q x w,hp]
      exact hG.1
    have hh : 1-‖bareFeatureMean p T (pack x q (nest q w))‖^2≤e := by rw [hp]; exact hG.2
    have H := physical_rotation_hits hn p m hδ q x w hr hw ha hh hno
      (by rw [hp]; exact hA)
    change rotateTogether T r ω ∈ frozenManyEvent p δ α (frozenEta (m+1) e) m
    rw [← hp]
    exact H
  have hμreal : μ.real A ≤ μ.real B :=
    ENNReal.toReal_mono (measure_ne_top μ B) (measure_mono_ae hab)
  have hr : (1:ℝ) ≤ 2*μ.real B := by linarith
  have hh := ENNReal.ofReal_le_ofReal hr
  rw [ENNReal.ofReal_one,ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),ENNReal.ofReal_ofNat,
    Measure.real,ENNReal.ofReal_toReal (measure_ne_top μ B)] at hh
  exact hh

/-- Exact original frozen common-cut finite comparison, with no half-rotations
    premise. For the strictly frozen expansion set α=d_p and e=e_p, then take n
    first and finally p, when the two transparent small-e inequalities hold. -/
theorem original_frozen_common_cut (hn : 0<n) (p : ℕ) (V : Spin n → ℝ)
    {Γ δ : ℝ} (hΓ : 0≤Γ) (hδ : 0<δ) (α e : ℝ) (he : 0<e)
    (m : ℕ) (hm : 2≤m+1) (hehalf : ((m+1:ℕ):ℝ)*Real.sqrt e≤1/2)
    (heta : frozenEta (m+1) e≤1) :
    (∫ ω in warmFeatureCrop p (((m:ℝ)+1)*δ) α e,
      Real.exp (actionV (((m:ℝ)+1)*δ) V ω) ∂bareN n (((m:ℝ)+1)*δ) Γ) ≤
      2*(2:ℝ)^((n:ℝ)*(((m+1:ℕ):ℝ)/2-1)) *
      (∫ ω in warmFeatureCrop p (2*δ) (2*α)
        (2*frozenEta (m+1) e-(frozenEta (m+1) e)^2),
        Real.exp (actionV (2*δ) V ω) ∂bareN n (2*δ) Γ)^(((m+1:ℕ):ℝ)/2) := by
  let T := ((m:ℝ)+1)*δ
  have hT : 0<T := by dsimp [T]; positivity
  let μ := rotationProb T
  haveI : IsProbabilityMeasure μ := rotationProb_probability hT
  let C := warmFeatureCrop (n:=n) p T α e
  let G := C ∩ {ω | ∀ i, ValidPackedClock T (ω i)}
  have hclockSet : MeasurableSet {ω : Paths n | ∀ i, ValidPackedClock T (ω i)} := by
    rw [show {ω : Paths n | ∀ i, ValidPackedClock T (ω i)} =
      ⋂ i : Fin n, {ω : Paths n | ValidPackedClock T (ω i)} by ext ω; simp]
    exact MeasurableSet.iInter fun i => (packedClock_meas T).preimage (measurable_pi_apply i)
  have hG : MeasurableSet G := (warmFeatureCrop_meas p T α e).inter hclockSet
  have H := original_frozen_transfer_to_crop hn p V hΓ hδ α (frozenEta (m+1) e)
    heta m hm (rotationProb_support T) hG
    (fun ω hω => actual_original_half_rotations hn p m hδ ω he hehalf hω.2 hω.1)
  have hGae : G =ᵐ[bareN n T Γ] C := by
    filter_upwards [bareN_validClock n hT.le hΓ] with ω hω
    change ((ω∈C) ∧ ∀ i, ValidPackedClock T (ω i)) = (ω∈C)
    simp [hω]
  rw [setIntegral_congr_set hGae] at H
  exact H

#print axioms actual_original_half_rotations
#print axioms original_frozen_common_cut
end Paper3.OpenGlue
