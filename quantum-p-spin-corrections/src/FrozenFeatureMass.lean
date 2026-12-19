module

public import FrozenFeatureFinite
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section

noncomputable section
open MeasureTheory Finset Filter
open scoped Classical ENNReal

namespace Paper3.FrozenUpper

def initTilt (b : Bool) (s : ℝ) (w : Loop) :=
  if w.1=b then (if w.2.1=0 then 1 else Real.exp (-s)) else 0

def activeMass (L Γ s : ℝ) := 1 + Real.exp (-s)*(Real.cosh (L*Γ)-1)

theorem initTilt_meas (b : Bool) (s : ℝ) : Measurable (initTilt b s) := by
  unfold initTilt
  exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
    ((measurable_of_countable (fun k : ℕ => if k=0 then (1:ℝ) else Real.exp (-s))).comp measurable_snd.fst)
    measurable_const

theorem initTilt_nn (b : Bool) (s : ℝ) (w : Loop) : 0 ≤ initTilt b s w := by
  unfold initTilt
  split
  · split <;> positivity
  · exact le_rfl

theorem initTilt_int (b : Bool) (s : ℝ) (μ : Measure Loop) [IsFiniteMeasure μ] :
    Integrable (initTilt b s) μ := by
  apply Integrable.of_bound (initTilt_meas b s).aestronglyMeasurable (1+Real.exp (-s))
  apply ae_of_all
  intro w
  rw [Real.norm_eq_abs,abs_of_nonneg (initTilt_nn b s w)]
  unfold initTilt
  split
  · split <;> linarith [Real.exp_pos (-s)]
  · linarith [Real.exp_pos (-s)]

theorem integral_initTilt {L Γ : ℝ} (hL : 0 ≤ L) (hΓ : 0 ≤ Γ) (s : ℝ) (b : Bool) :
    (∫ w, initTilt b s w ∂bare L Γ) = activeMass L Γ s / 2 := by
  let f := initTilt b s
  have hfin : IsFiniteMeasure (bare L Γ) := ⟨by rw [bare_mass hL hΓ]; exact ENNReal.ofReal_lt_top⟩
  have hi := initTilt_int b s (bare L Γ)
  change (∫ w, f w ∂bare L Γ) = _
  unfold bare at hi ⊢
  rw [integral_sum_measure hi]
  let a : ℕ → ℝ := fun k => (L*Γ)^(2*k)/(Nat.factorial (2*k):ℝ)
  have hterm (k : ℕ) :
      (∫ w, f w ∂ENNReal.ofReal (Γ^(2*k)/(Nat.factorial (2*k):ℝ)/2) •
       ((cube L k).map (encode k false)+(cube L k).map (encode k true))) =
       a k * (if k=0 then 1 else Real.exp (-s))/2 := by
    have hcube : IsFiniteMeasure (cube L k) := ⟨by rw [cube_mass hL]; exact ENNReal.ofReal_lt_top⟩
    have hmap (z : Bool) : Integrable f ((cube L k).map (encode k z)) := by
      letI := (cube L k).isFiniteMeasure_map (encode k z)
      exact initTilt_int b s _
    rw [integral_smul_measure,integral_add_measure (hmap false) (hmap true),
      integral_map (encode_meas _ _).aemeasurable (hmap false).aestronglyMeasurable,
      integral_map (encode_meas _ _).aemeasurable (hmap true).aestronglyMeasurable,
      ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
    have hcst (a : ℝ) : (∫ _u : Fin (2*k) → ℝ, a ∂cube L k) = L^(2*k)*a := by
      rw [integral_const,smul_eq_mul,measureReal_def,cube_mass hL,ENNReal.toReal_ofReal (by positivity)]
    have he (z : Bool) : (∫ u, f (encode k z u) ∂cube L k) =
        L^(2*k)*(if z=b then (if k=0 then 1 else Real.exp (-s)) else 0) := by
      rw [← hcst (if z=b then (if k=0 then 1 else Real.exp (-s)) else 0)]
      exact integral_congr_ae (ae_of_all _ (fun u => by simp [f,initTilt,encode]))
    rw [he false,he true]
    cases b <;> by_cases hk : k=0 <;> simp [a,mul_pow,hk] <;> ring
  have hsum : (∑' k, (∫ w, f w ∂ENNReal.ofReal (Γ^(2*k)/(Nat.factorial (2*k):ℝ)/2) •
       ((cube L k).map (encode k false)+(cube L k).map (encode k true)))) =
       ∑' k, a k * (if k=0 then 1 else Real.exp (-s))/2 := tsum_congr hterm
  change (∑' k, (∫ w, f w ∂ENNReal.ofReal (Γ^(2*k)/(Nat.factorial (2*k):ℝ)/2) •
       ((cube L k).map (encode k false)+(cube L k).map (encode k true)))) = _
  rw [hsum]
  have ha : HasSum a (Real.cosh (L*Γ)) := even_exp _
  have hb : HasSum (fun k : ℕ => if k=0 then 1-Real.exp (-s) else 0) (1-Real.exp (-s)) :=
    hasSum_ite_eq 0 _
  have hc (k : ℕ) : a k * (if k=0 then 1 else Real.exp (-s))/2 =
      (Real.exp (-s)*a k + (if k=0 then 1-Real.exp (-s) else 0))/2 := by
    by_cases h : k=0
    · subst k
      simp [a]
      <;> ring
    · simp [h,mul_comm]
  simp_rw [hc]
  rw [(((ha.mul_left (Real.exp (-s))).add hb).div_const 2).tsum_eq]
  unfold activeMass
  ring

theorem product_initTilt {n : ℕ} {L Γ : ℝ} (hL : 0 ≤ L) (hΓ : 0 ≤ Γ)
    (s : ℝ) (y : Spin n) :
    (∫ w, ∏ i, initTilt (y i) s (w i) ∂bareN n L Γ) = (activeMass L Γ s/2)^n := by
  have hfin : IsFiniteMeasure (bare L Γ) := ⟨by rw [bare_mass hL hΓ]; exact ENNReal.ofReal_lt_top⟩
  unfold bareN
  rw [integral_fintype_prod_eq_prod]
  simp [integral_initTilt hL hΓ,div_pow]

theorem initTilt_value {n : ℕ} (s : ℝ) (w : Paths n) (y : Spin n) :
    (∏ i, initTilt (y i) s (w i)) =
      if initial w = y then Real.exp (-s*(Cut.active w:ℝ)) else 0 := by
  by_cases hy : initial w = y
  · rw [if_pos hy]
    have hsign (i : Fin n) : (w i).1 = y i := congrFun hy i
    have hprod (i : Fin n) : initTilt (y i) s (w i) =
        Real.exp (-s*(if 0 < (w i).2.1 then 1 else 0)) := by
      unfold initTilt
      rw [if_pos (hsign i)]
      by_cases h : (w i).2.1 = 0
      · simp [h]
      · have hh : 0 < (w i).2.1 := Nat.pos_of_ne_zero h
        simp [h,hh]
    simp_rw [hprod,← Real.exp_sum,← mul_sum]
    unfold Cut.active
    rw [Finset.card_filter]
    push_cast
    simp
  · rw [if_neg hy]
    have hn : ∃ i, (w i).1 ≠ y i := by
      by_contra! hh
      exact hy (funext hh)
    obtain ⟨i,hi⟩ := hn
    apply Finset.prod_eq_zero (s:=univ) (Finset.mem_univ i)
    simp [initTilt,hi]

theorem product_initTilt_integrable {n : ℕ} {L Γ : ℝ} (hL : 0 ≤ L) (hΓ : 0 ≤ Γ)
    (s : ℝ) (y : Spin n) :
    Integrable (fun w : Paths n => ∏ i, initTilt (y i) s (w i)) (bareN n L Γ) := by
  have hfin : IsFiniteMeasure (bare L Γ) := ⟨by rw [bare_mass hL hΓ]; exact ENNReal.ofReal_lt_top⟩
  have hbfin : IsFiniteMeasure (bareN n L Γ) :=
    ⟨by rw [bareN_mass n hL hΓ]; exact ENNReal.ofReal_lt_top⟩
  have hmeas : Measurable (fun w : Paths n => ∏ i, initTilt (y i) s (w i)) :=
    Finset.measurable_prod univ (fun i _ => (initTilt_meas (y i) s).comp (measurable_pi_apply i))
  refine Integrable.of_bound hmeas.aestronglyMeasurable (∏ _ : Fin n, (1+Real.exp (-s))) ?_
  apply ae_of_all
  intro w
  change ‖∏ i, initTilt (y i) s (w i)‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (Finset.prod_nonneg fun _ _ => initTilt_nn _ _ _)]
  apply Finset.prod_le_prod₀ (fun _ _ => initTilt_nn _ _ _)
  intro i _
  unfold initTilt
  split
  · split <;> linarith [Real.exp_pos (-s)]
  · linarith [Real.exp_pos (-s)]

theorem init_activity_mass {n : ℕ} {L Γ s : ℝ} (hL : 0 ≤ L) (hΓ : 0 ≤ Γ)
    (hs : 0 ≤ s) (y : Spin n) (R : ℕ) :
    (bareN n L Γ).real {w : Paths n | initial w = y ∧ Cut.active w ≤ R} ≤
      Real.exp (s*R)*(activeMass L Γ s/2)^n := by
  let E : Set (Paths n) := {w | initial w = y ∧ Cut.active w ≤ R}
  have hinit : Measurable (initial (n:=n)) :=
    measurable_pi_iff.mpr (fun i => (measurable_pi_apply i).fst)
  have hE : MeasurableSet E :=
    (measurableSet_eq_fun hinit measurable_const).inter (measurableSet_le (Cut.active_meas n) measurable_const)
  have hfin : IsFiniteMeasure (bare L Γ) := ⟨by rw [bare_mass hL hΓ]; exact ENNReal.ofReal_lt_top⟩
  have hbfin : IsFiniteMeasure (bareN n L Γ) :=
    ⟨by rw [bareN_mass n hL hΓ]; exact ENNReal.ofReal_lt_top⟩
  have he : (bareN n L Γ).real E = ∫ w, E.indicator (fun _ => (1:ℝ)) w ∂bareN n L Γ := by
    rw [integral_indicator hE,integral_const,smul_eq_mul,mul_one]
    simp [measureReal_def]
  have hm := product_initTilt_integrable hL hΓ s y
  rw [he,← product_initTilt hL hΓ s y,← integral_const_mul]
  apply integral_mono ((integrable_const _).indicator hE) (hm.const_mul _)
  intro w
  change E.indicator (fun _ => (1:ℝ)) w ≤ Real.exp (s*R)*(∏ i, initTilt (y i) s (w i))
  rw [initTilt_value]
  by_cases h : w ∈ E
  · have h' : initial w = y ∧ Cut.active w ≤ R := h
    rw [Set.indicator_of_mem h,if_pos h'.1,← Real.exp_add, ← Real.exp_zero]
    rw [Real.exp_le_exp]
    have hw : ((Cut.active w):ℝ) ≤ R := by exact_mod_cast h'.2
    nlinarith
  · rw [Set.indicator_of_notMem h]
    split <;> positivity

end Paper3.FrozenUpper
#print axioms Paper3.FrozenUpper.integral_initTilt
#print axioms Paper3.FrozenUpper.init_activity_mass
