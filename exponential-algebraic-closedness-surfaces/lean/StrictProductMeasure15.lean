module
public import StrictTransitionIntegrals15
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory Measure
namespace EAC.ResultI.StrictCone
variable {d : ℕ}

theorem ae_torus (d : ℕ) : ∀ᵐ t : Vec d, Torus t :=
  eventually_all.mpr fun j => Measure.ae_eval_ne (fun _ : Fin d => (volume : Measure ℂ)) j 0

theorem wholeCut_eventually_one {t : Vec d} (ht : Torus t) :
    (fun e : ℝ => wholeCut e t) =ᶠ[𝓝[>] (0:ℝ)] 1 := by
  have small : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ i, e < ‖t i‖/2 :=
    eventually_all.mpr fun i => eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (half_pos (norm_pos_iff.mpr (ht i))))
  filter_upwards [small,self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with e he ep
  unfold wholeCut
  apply Finset.prod_eq_one
  intro i _
  change ((radialCut e (t i) : ℝ) : ℂ) = 1
  rw [radialCut_high ep _ (by linarith [he i]),Complex.ofReal_one]

theorem wholeCut_integral {f : Vec d → ℂ} (hf : Integrable f) :
    Tendsto (fun e : ℝ => ∫ t, wholeCut e t * f t) (𝓝[>] 0) (𝓝 (∫ t, f t)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun t => ‖f t‖)
      (.of_forall fun e => (wholeCut_c1 e).continuous.aestronglyMeasurable.mul hf.aestronglyMeasurable)
      (.of_forall fun e => .of_forall fun t => (norm_mul ..).le.trans
        (mul_le_of_le_one_left (norm_nonneg _) (wholeCut_norm_le e t))) hf.norm
  filter_upwards [ae_torus d] with t ht
  apply tendsto_const_nhds.congr'
  filter_upwards [wholeCut_eventually_one ht] with e he
  simp [show wholeCut e t = 1 from he]

def unitPoly (d : ℕ) : Set (Vec d) := Set.univ.pi (fun _ => ball (0:ℂ) 1)
theorem tangential_restrict (d : ℕ) : tangentialMeasure d = volume.restrict (unitPoly d) :=
  (Measure.restrict_pi_pi (fun _ : Fin d => (volume : Measure ℂ)) (fun _ => ball 0 1)).symm

theorem annulus_fubini (j : Fin (d+1)) (s : Set ℂ) {f : Vec (d+1) → ℂ} (hf : Integrable f)
    (supp : ∀ t, f t ≠ 0 → t j ∈ s ∧ j.removeNth t ∈ unitPoly d) :
    ∫ t, f t = ∫ y, (∫ z in s, f (j.insertNth z y)) ∂(tangentialMeasure d) := by
  let q := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => ℂ) j
  have mq := (volume_preserving_piFinSuccAbove (fun _ : Fin (d+1) => ℂ) j).symm
  let h (p : ℂ × Vec d) := f (j.insertNth p.1 p.2)
  have hi : Integrable h := mq.integrable_comp_emb q.symm.measurableEmbedding |>.mpr hf
  calc
    ∫ t, f t = ∫ p : ℂ × Vec d, h p := (mq.integral_comp' f).symm
    _ = ∫ y, ∫ z, h (z,y) := integral_prod_symm _ hi
    _ = _ := by
      rw [tangential_restrict, setIntegral_eq_integral_of_forall_compl_eq_zero]
      · apply integral_congr_ae; apply Eventually.of_forall; intro y
        apply (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm
        intro z hz; by_contra bad
        exact hz (by simpa using (supp _ bad).1)
      · intro y hy
        apply setIntegral_eq_zero_of_forall_eq_zero
        intro z _; by_contra bad
        exact hy (by simpa using (supp _ bad).2)

end EAC.ResultI.StrictCone
end
