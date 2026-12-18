module

public import PhysicalEvent
public import PhysicalBareRotate
@[expose] public section

noncomputable section
open MeasureTheory Filter Finset
open scoped ENNReal
namespace Paper3.PhysicalGlue
open Paper3.Labels Paper3.Cut

def ValidPackedClock (T : ℝ) (ω : Loop) : Prop :=
  (∀ j : ℕ, j < 2*ω.2.1 → ω.2.2 j ∈ Set.Ioc 0 T) ∧
  (∀ j : ℕ, ¬ j < 2*ω.2.1 → ω.2.2 j = 0)

theorem packedClock_meas (T : ℝ) : MeasurableSet {ω : Loop | ValidPackedClock T ω} := by
  unfold ValidPackedClock
  have h₁ (j : ℕ) : MeasurableSet {ω : Loop | j < 2*ω.2.1} :=
    measurableSet_lt measurable_const (measurable_const.mul measurable_snd.fst)
  have h₂ (j : ℕ) : MeasurableSet {ω : Loop | ω.2.2 j ∈ Set.Ioc 0 T} :=
    measurableSet_Ioc.preimage ((measurable_pi_apply j).comp measurable_snd.snd)
  have h₃ (j : ℕ) : MeasurableSet {ω : Loop | ω.2.2 j = 0} :=
    measurableSet_eq_fun ((measurable_pi_apply j).comp measurable_snd.snd) measurable_const
  convert (MeasurableSet.iInter (fun j => (h₁ j).compl.union (h₂ j))).inter
    (MeasurableSet.iInter (fun j => (h₁ j).union (h₃ j))) using 1
  ext ω
  simp [imp_iff_not_or,or_comm]

theorem cube_clock_support (T : ℝ) (k : ℕ) :
    ∀ᵐ u ∂cube T k, ∀ i, u i ∈ Set.Ioc 0 T := by
  apply ae_all_iff.mpr
  intro j
  apply (Measure.quasiMeasurePreserving_eval (fun _ : Fin (2*k) => Latest.timeLaw T) j).ae
  unfold Latest.timeLaw
  rw [← restrict_Ioc_eq_restrict_Icc]
  exact ae_restrict_mem measurableSet_Ioc

theorem valid_encode {T : ℝ} {k : ℕ} {b : Bool} {u : Fin (2*k) → ℝ} (hu : ∀ i, u i ∈ Set.Ioc 0 T) :
    ValidPackedClock T (encode k b u) := by
  constructor
  · intro j hj
    change j < 2*k at hj
    simpa [encode,hj] using hu ⟨j,hj⟩
  · intro j hj
    change ¬j < 2*k at hj
    simp [encode,hj]

theorem bare_validClock (T Γ : ℝ) : ∀ᵐ ω ∂bare T Γ, ValidPackedClock T ω := by
  unfold bare
  apply Measure.ae_sum_iff.mpr
  intro k
  apply Measure.ae_smul_measure
  rw [ae_add_measure_iff]
  constructor
  · exact ((ae_map_iff (encode_meas k false).aemeasurable (packedClock_meas T)).mpr
      ((cube_clock_support T k).mono (fun u hu => valid_encode hu)))
  · exact ((ae_map_iff (encode_meas k true).aemeasurable (packedClock_meas T)).mpr
      ((cube_clock_support T k).mono (fun u hu => valid_encode hu)))

theorem bareN_validClock (n : ℕ) {T Γ : ℝ} (hT : 0 ≤ T) (hΓ : 0 ≤ Γ) :
    ∀ᵐ ω ∂bareN n T Γ, ∀ i, ValidPackedClock T (ω i) := by
  haveI : IsFiniteMeasure (bare T Γ) := ⟨by rw [bare_mass hT hΓ]; exact ENNReal.ofReal_lt_top⟩
  apply ae_all_iff.mpr
  intro i
  exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => bare T Γ) i).ae (bare_validClock T Γ)

theorem pack_rotates {n : ℕ} (q : Profile n) (x : Spin n) (u : Slots q → ℝ) (T r : ℝ) :
    (fun i => rotateLoop T r (pack x q (nest q u) i)) =
    pack (atTime (site (twice q)) x u r) q (nest q (rotateClocks T r u)) := by
  funext i
  have he := congrFun (actual_pack_state (x:=x) u r) i
  change value (pack x q (nest q u) i) r = atTime (site (twice q)) x u r i at he
  change rotateLoop T r (encode (q i) (x i) (nest q u i)) =
    encode (q i) (atTime (site (twice q)) x u r i) (nest q (rotateClocks T r u) i)
  rw [← he]
  simp only [pack]
  rw [rotateLoop_encode,value_encode_formula]
  rfl

theorem rotate_packed_action {n : ℕ} (q : Profile n) (x : Spin n) (u : Slots q → ℝ)
    (V : Spin n → ℝ) {T r : ℝ} (hr : 0 ≤ r) (hrt : r ≤ T) (hu : ∀ j, u j ∈ Set.Ioc 0 T) :
    actionV T V (fun i => rotateLoop T r (pack x q (nest q u) i)) =
      actionV T V (pack x q (nest q u)) := by
  rw [pack_rotates]
  have hc : finalSpin (site (twice q)) x = x := by
    rw [finalSpin,site_count,closed_iff]
    intro i
    simp [twice]
  unfold actionV
  simp_rw [actual_pack_state]
  exact rotate_work V (site (twice q)) x u hr hrt hu hc

theorem reconstruct_clock {n : ℕ} {T : ℝ} {ω : Paths n} (hω : ∀ i, ValidPackedClock T (ω i)) :
    pack (fun i => (ω i).1) (fun i => (ω i).2.1) (nest _ (rawSlots _ ω)) = ω := by
  funext i
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · rfl
    · funext j
      by_cases hj : j < 2*(ω i).2.1
      · simp [pack,encode,nest,rawSlots,hj]
      · have hz := (hω i).2 j hj
        simp [pack,encode,hj,hz]

theorem rotate_bareN_action {n : ℕ} (V : Spin n → ℝ) {T r Γ : ℝ}
    (hr : 0 ≤ r) (hrt : r ≤ T) (hΓ : 0 ≤ Γ) :
    ∀ᵐ ω ∂bareN n T Γ,
      actionV T V (fun i => rotateLoop T r (ω i)) = actionV T V ω := by
  filter_upwards [bareN_validClock n (hr.trans hrt) hΓ] with ω hω
  let q : Profile n := fun i => (ω i).2.1
  let x : Spin n := fun i => (ω i).1
  let u := rawSlots q ω
  have hu (j : Slots q) : u j ∈ Set.Ioc 0 T := (hω j.1).1 j.2 j.2.isLt
  have hp : pack x q (nest q u) = ω := reconstruct_clock hω
  simpa only [hp] using rotate_packed_action q x u V hr hrt hu

/-- Genuine Gibbs weight invariance at fixed disorder, now for the actual original loop law. -/
theorem rotate_weighted_bareN {n : ℕ} (V : Spin n → ℝ) {T r Γ : ℝ}
    (hr : 0 ≤ r) (hrt : r ≤ T) (hΓ : 0 ≤ Γ) (F : Paths n → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (actionV T V ω)) * F (fun i => rotateLoop T r (ω i)) ∂bareN n T Γ) =
      ∫⁻ ω, ENNReal.ofReal (Real.exp (actionV T V ω)) * F ω ∂bareN n T Γ := by
  have hp := rotate_bareN_preserves n hr hrt hΓ
  calc
    _ = ∫⁻ ω, ENNReal.ofReal (Real.exp (actionV T V (fun i => rotateLoop T r (ω i)))) *
          F (fun i => rotateLoop T r (ω i)) ∂bareN n T Γ := by
      apply lintegral_congr_ae
      filter_upwards [rotate_bareN_action V hr hrt hΓ] with ω hω
      rw [hω]
    _ = _ := hp.lintegral_comp ((measurable_actionV V T).exp.ennreal_ofReal.mul hF)

#print axioms bareN_validClock
#print axioms rotate_bareN_action
#print axioms rotate_weighted_bareN
end Paper3.PhysicalGlue

