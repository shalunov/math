module

public import Compression
public import Paper3.Occupation

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
namespace Paper3.UnfrozenUpper

/-- No ordering/sorting computation is needed: after applying the
    monotone time change, at a.e. observation time every coordinate
    of the true parity count agrees. -/
theorem keep_value_ae {L : ℝ} (hL : 0≤L) {C : Set ℝ}
    (hC : MeasurableSet C) (hCL : C⊆Icc 0 L) (k : ℕ) (b : Bool)
    (u : Fin (2*k) → ℝ) :
    let a := clock (volume.restrict C)
    ∀ᵐ t ∂volume.restrict C,
      Paper3.value (Paper3.encode k b u) t =
      Paper3.value (Paper3.encode k b (a ∘ u)) (a t) := by
  let a := clock (volume.restrict C)
  let ν : Measure ℝ := volume.restrict (Icc 0 (volume.real C))
  have hpres : MeasurePreserving a (volume.restrict C) ν := keepClockPreserving hL hC hCL
  have hmono : Monotone a := by
    haveI : IsFiniteMeasure (volume.restrict C) := isFiniteMeasure_restrict.mpr
      (ne_of_lt ((measure_mono hCL).trans_lt measure_Icc_lt_top))
    exact clock_mono _
  have hne (i : Fin (2*k)) : ∀ᵐ t ∂volume.restrict C, a t ≠ a (u i) := by
    have hh : ∀ᵐ s ∂ν, s ≠ a (u i) := by
      rw [ae_iff]
      simpa [not_not] using (measure_singleton (μ:=ν) (a (u i)))
    exact hpres.quasiMeasurePreserving.tendsto_ae.eventually hh
  have hall : ∀ᵐ t ∂volume.restrict C, ∀ i, a t ≠ a (u i) := ae_all_iff.mpr hne
  change ∀ᵐ t ∂volume.restrict C,
      Paper3.value (Paper3.encode k b u) t =
      Paper3.value (Paper3.encode k b (a ∘ u)) (a t)
  filter_upwards [hall] with t ht
  have hi (i : Fin (2*k)) : u i≤t ↔ a (u i)≤a t := by
    refine ⟨fun h=>hmono h,fun h=>le_of_not_gt fun h' => ht i (le_antisymm (hmono h'.le) h)⟩
  have hsum :
      (∑ j ∈ Finset.range (2*k), if (Paper3.encode k b u).2.2 j ≤ t then (1:ℕ) else 0) =
      ∑ j ∈ Finset.range (2*k), if (Paper3.encode k b (a ∘ u)).2.2 j ≤ a t then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    simp only [Paper3.encode,dif_pos hj',Function.comp_apply,hi]
  change xor b (decide (((∑ j ∈ Finset.range (2*k),
       if (Paper3.encode k b u).2.2 j ≤ t then (1:ℕ) else 0) % 2) = 1)) =
    xor b (decide (((∑ j ∈ Finset.range (2*k),
       if (Paper3.encode k b (a ∘ u)).2.2 j ≤ a t then (1:ℕ) else 0) % 2) = 1))
  rw [hsum]

/-- Initial-sign-away durations calculated via the exact Pass4 value
    observable are transported under the kept clock. Applies to all
    unordered tuples, including coincident clock values. -/
theorem keep_occupation {L : ℝ} (hL : 0≤L) {C : Set ℝ}
    (hC : MeasurableSet C) (hCL : C⊆Icc 0 L) (k : ℕ) (b : Bool)
    (u : Fin (2*k) → ℝ) (s : Bool) :
    let a := clock (volume.restrict C)
    (∫ t in C, (if Paper3.value (Paper3.encode k b u) t = s then (1:ℝ) else 0)) =
      ∫ t in Icc (0:ℝ) (volume.real C),
        (if Paper3.value (Paper3.encode k b (a ∘ u)) t = s then (1:ℝ) else 0) := by
  let a := clock (volume.restrict C)
  let f : ℝ → ℝ := fun t => if Paper3.value (Paper3.encode k b (a ∘ u)) t = s then 1 else 0
  have hp := keepClockPreserving hL hC hCL
  have hmeas : Measurable f := by
    have hv : Measurable (fun t => Paper3.value (Paper3.encode k b (a ∘ u)) t) :=
      Paper3.measurable_value.comp (f := fun t : ℝ => (Paper3.encode k b (a ∘ u), t)) (measurable_const.prodMk measurable_id)
    exact Measurable.ite (measurableSet_eq_fun hv measurable_const) measurable_const measurable_const
  change _ = ∫ t in Icc (0:ℝ) (volume.real C), f t
  rw [← hp.map_eq, integral_map hp.measurable.aemeasurable hmeas.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [keep_value_ae hL hC hCL k b u] with t ht
  dsimp [f]
  rw [ht]

/-- Exact no-deletion reward over the real, arbitrary even-clock cube.
    For the upper coefficient use the reward y ↦ exp(−k y), then sum
    both choices of the sign. -/
theorem keep_cube_reward {L : ℝ} (hL : 0≤L) {C : Set ℝ}
    (hC : MeasurableSet C) (hCL : C⊆Icc 0 L) (k : ℕ) (b s : Bool)
    (g : ℝ → ℝ) (hg : Measurable g) :
    (∫ u : Fin (2*k) → ℝ,
       g (∫ t in C, (if Paper3.value (Paper3.encode k b u) t = s then (1:ℝ) else 0))
       ∂Measure.pi (fun _ : Fin (2*k) => volume.restrict C)) =
    ∫ u : Fin (2*k) → ℝ,
       g (∫ t in Icc (0:ℝ) (volume.real C),
        (if Paper3.value (Paper3.encode k b u) t = s then (1:ℝ) else 0))
       ∂Paper3.cube (volume.real C) k := by
  let ell := volume.real C
  let a := clock (volume.restrict C)
  let f : (Fin (2*k) → ℝ) → ℝ := fun u => g (∫ t in Icc (0:ℝ) ell,
    (if Paper3.value (Paper3.encode k b u) t = s then (1:ℝ) else 0))
  have hprod := keepClockProduct hL hC hCL (2*k)
  have hp : MeasurePreserving (fun (u : Fin (2*k) → ℝ) => a ∘ u)
      (Measure.pi (fun _ : Fin (2*k) => volume.restrict C)) (Paper3.cube ell k) := hprod
  have hval : Measurable (fun z : (Fin (2*k) → ℝ) × ℝ =>
      Paper3.value (Paper3.encode k b z.1) z.2) :=
    Paper3.measurable_value.comp (f := fun z : (Fin (2*k) → ℝ) × ℝ => (Paper3.encode k b z.1, z.2)) (((Paper3.encode_meas k b).comp measurable_fst).prodMk measurable_snd)
  have hval' : Measurable (fun z : (Fin (2*k) → ℝ) × ℝ =>
      if Paper3.value (Paper3.encode k b z.1) z.2 = s then (1:ℝ) else 0) :=
    Measurable.ite (measurableSet_eq_fun hval measurable_const) measurable_const measurable_const
  have hf : Measurable f := hg.comp
    (hval'.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Icc (0:ℝ) ell))).measurable
  change _ = ∫ u, f u ∂Paper3.cube ell k
  rw [← hp.map_eq, integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [] with u
  dsimp [f]
  rw [keep_occupation hL hC hCL k b u s]

end Paper3.UnfrozenUpper

open Paper3.UnfrozenUpper
#print axioms keep_value_ae
#print axioms keep_occupation
#print axioms keep_cube_reward
