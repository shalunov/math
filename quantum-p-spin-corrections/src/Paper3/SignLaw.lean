module

public import Paper3.Majority
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace Paper3.Lap
open Cut Thermo
attribute [local instance] PiCountable.metricSpace
variable {n p : ℕ} {β Γ : ℝ}
theorem split_law (β Γ : ℝ) (hf : IsFiniteMeasure (bare β Γ)) :
    (bare β Γ).map (fun w => (orient β w,shape β w)) = fair.prod ((bare β Γ).map (shape β)) := by
  let μ := bare β Γ
  let g := fun w => (orient β w,shape β w)
  have hg : Measurable g := (orient_meas _).prodMk (shape_meas _)
  ext S hS
  have hm := (flip_preserving β Γ).measure_preimage (hg hS).nullMeasurableSet
  have he : μ (g ⁻¹' S) + μ (g ⁻¹' S) =
      μ (shape β ⁻¹' (Prod.mk false ⁻¹' S)) + μ (shape β ⁻¹' (Prod.mk true ⁻¹' S)) := by
    change μ (reflect ⁻¹' g ⁻¹' S) = μ (g ⁻¹' S) at hm
    conv_lhs => rhs; rw [← hm]
    rw [← lintegral_indicator_one (hg hS),← lintegral_indicator_one (flip_meas (hg hS)),
      ← lintegral_indicator_one (shape_meas β (measurable_prodMk_left hS)),
      ← lintegral_indicator_one (shape_meas β (measurable_prodMk_left hS)),
      ← lintegral_add_left (measurable_one.indicator (hg hS)),
      ← lintegral_add_left (measurable_one.indicator (shape_meas β (measurable_prodMk_left hS)))]
    apply lintegral_congr
    intro w
    simp only [Set.indicator,Set.mem_preimage,g,flip_orient,flip_shape]
    cases orient β w <;> simp [add_comm]
  rw [Measure.map_apply hg hS,Measure.prod_apply hS,fair,lintegral_smul_measure,
    lintegral_add_measure,lintegral_dirac,lintegral_dirac,
    Measure.map_apply (shape_meas β) (measurable_prodMk_left hS),
    Measure.map_apply (shape_meas β) (measurable_prodMk_left hS),← he,
    smul_eq_mul,mul_add,← add_mul,← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num
  rfl

theorem factorization (β Γ : ℝ) (hβ : 0 < β) (hΓ : 0 < Γ) :
    Measurable (orient β) ∧ Measurable (shape β) ∧
    (bare β Γ).map (fun w => (orient β w,shape β w)) =
      fair.prod ((bare β Γ).map (shape β)) :=
  ⟨orient_meas _,shape_meas _,split_law _ _ (bare_fin hβ.le hΓ.le)⟩

def atom (b : Bool) : Loop := (b,0,fun _ => 0)

theorem atom_balance (hβ : 0 < β) (b : Bool) : balance β (atom b) = β*pm b := by
  simp [balance,atom,Paper3.value,Measure.real,Real.volume_Icc,hβ.le]

theorem atom_shape (hβ : 0 < β) (b : Bool) : shape β (atom b) = atom true := by
  simp only [shape,orient,atom_balance hβ]
  cases b <;> simp [pm,hβ,hβ.ne',not_lt.mpr hβ.le,reflect,atom]

theorem static_wei (hβ : 0 < β) (Γ : ℝ) (b : Bool) :
    bare β Γ {atom b} = ENNReal.ofReal (1/2) := by
  simp only [bare,Measure.sum_apply _ (measurableSet_singleton _)]
  rw [tsum_eq_single 0]
  · rw [Measure.smul_apply,Measure.add_apply,Measure.map_apply (encode_meas _ _) (measurableSet_singleton _),
      Measure.map_apply (encode_meas _ _) (measurableSet_singleton _)]
    cases b <;> simp [Set.preimage,atom,encode,cube_mass hβ.le]
  intro k hk
  rw [Measure.smul_apply,Measure.add_apply,Measure.map_apply (encode_meas _ _) (measurableSet_singleton _),
    Measure.map_apply (encode_meas _ _) (measurableSet_singleton _)]
  simp [Set.preimage,atom,encode,hk]

theorem shape_atom (hβ : 0 < β) (Γ : ℝ) :
    ((bare β Γ).map (shape β)) {atom true} = 1 := by
  have he : shape β ⁻¹' {atom true} = {atom false} ∪ {atom true} := by
    ext w
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_union]
    constructor
    · intro hw
      have h := recover β w
      rw [hw] at h
      split at h
      · exact Or.inr h.symm
      exact Or.inl h.symm
    rintro (rfl|rfl) <;> exact atom_shape hβ _
  rw [Measure.map_apply (shape_meas β) (measurableSet_singleton _),he,
    measure_union (by simp [atom]) (measurableSet_singleton _),static_wei hβ,static_wei hβ,
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num
end Paper3.Lap
