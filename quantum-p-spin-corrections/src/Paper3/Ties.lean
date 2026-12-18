module

public import Paper3.LastJump
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace Paper3.Lap
open Cut Thermo
attribute [local instance] PiCountable.metricSpace
variable {n p : ℕ} {β Γ : ℝ}
open Latest
variable {k : ℕ}
def tiesLast (β : ℝ) (i : Fin (2*k)) (b : Bool) :=
  {u : Fin (2*k) → ℝ | balance β (encode k b u) = 0 ∧ ∀ j, u j ≤ u i}

theorem last_null (β : ℝ) (i : Fin (2*k)) (b : Bool) :
    cube β k (tiesLast β i b) = 0 := by
  have htop : MeasurableSet {u : Fin (2*k) → ℝ | ∀ j, u j ≤ u i} := by
    rw [show {u : Fin (2*k) → ℝ | ∀ j, u j ≤ u i} = ⋂ j, {u | u j ≤ u i} by ext; simp]
    exact MeasurableSet.iInter fun j => measurableSet_le (measurable_pi_apply j) (measurable_pi_apply i)
  have hm : MeasurableSet (tiesLast β i b) :=
    (measurableSet_eq_fun ((balance_meas β).comp (encode_meas _ _)) measurable_const).inter
      htop
  change rect _ β _ = 0
  rw [← fill_law β i,Measure.map_apply (fill_meas i) hm,
    Measure.prod_apply_symm ((fill_meas i) hm)]
  rw [← lintegral_zero (μ:=rest β i)]
  apply lintegral_congr_ae
  filter_upwards with u
  rw [timeLaw,Measure.restrict_apply' measurableSet_Icc]
  apply Set.Subsingleton.measure_zero
  rintro r ⟨⟨hr,hmr⟩,hr₀,hr₁⟩ s ⟨⟨hs,hms⟩,hs₀,hs₁⟩
  have aux (r s : ℝ) (h₀ : 0 ≤ r) (h₁ : s ≤ β)
      (ha : balance β (encode k b (fill i (r,u))) = 0)
      (hb : balance β (encode k b (fill i (s,u))) = 0)
      (hc : ∀ j, fill i (r,u) j ≤ fill i (r,u) i) : ¬r < s := by
    intro h
    have hd := balance_diff i b u h₀ h₁ h (fun j hj => by simpa [fill,hj] using hc j)
    rw [ha,hb,sub_zero] at hd
    exact (mul_ne_zero (sub_ne_zero.mpr h.ne') (by cases b <;> norm_num [pm])) hd.symm
  exact le_antisymm (le_of_not_gt (aux s r hs₀ hr₁ hs hr hms))
    (le_of_not_gt (aux r s hr₀ hs₁ hr hs hmr))

theorem cube_null (hβ : 0 < β) (k : ℕ) (b : Bool) :
    cube β k (encode k b ⁻¹' {w | balance β w = 0}) = 0 := by
  by_cases hk : k = 0
  · subst k
    have he (u : Fin (2*0) → ℝ) : encode 0 b u = atom b := by simp [encode,atom]
    have hn : balance β (atom b) ≠ 0 := by
      rw [atom_balance hβ]; exact mul_ne_zero hβ.ne' (by cases b <;> norm_num [pm])
    simp [Set.preimage,he,hn]
  have : Nonempty (Fin (2*k)) := ⟨⟨0,by omega⟩⟩
  refine measure_mono_null (t:=⋃ i : Fin (2*k), tiesLast β i b) ?_
    (measure_iUnion_null fun i => last_null β i b)
  intro u hu
  obtain ⟨i,_,hi⟩ := exists_max_image univ u univ_nonempty
  exact Set.mem_iUnion.mpr ⟨i,hu,fun j => hi j (mem_univ _)⟩

theorem tie_null (hβ : 0 < β) (Γ : ℝ) : bare β Γ {w | balance β w = 0} = 0 := by
  have hm : MeasurableSet {w | balance β w = 0} :=
    measurableSet_eq_fun (balance_meas _) measurable_const
  rw [bare,Measure.sum_apply _ hm]
  simp only [Measure.smul_apply,Measure.add_apply,Measure.map_apply (encode_meas _ _) hm,
    cube_null hβ,add_zero,smul_zero,tsum_zero]

theorem strict_majority (hβ : 0 < β) (Γ : ℝ) :
    ∀ᵐ w ∂bare β Γ, 0 < balance β (shape β w) := by
  have he : ∀ᵐ w ∂bare β Γ, balance β w ≠ 0 := by
    simpa [ae_iff] using tie_null hβ Γ
  exact he.mono fun w hw => (shape_positive β w).2.symm ▸ abs_pos.mpr hw
end Paper3.Lap
