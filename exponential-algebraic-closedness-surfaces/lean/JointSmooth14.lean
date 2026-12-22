module
public import FibreDerivativeStep14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.FibreJoint14
open Geo SurfaceSigns Generic14 Capture14 ManyCapture14
variable {p : ℕ} {I : Type} {b : Bool}
theorem fderiv_as_grad {f : Space p → ℝ} {z : Space p} (hd : DifferentiableAt ℝ f z) :
    fderiv ℝ f z = grad f z := by
  ext d
  rw [Slope14.linear_expand]
  simp only [grad,sum_apply,smul_apply,ContinuousLinearMap.proj_apply,smul_eq_mul]
  apply Finset.sum_congr rfl;intro i _
  rw [delta_eq_part hd i,mul_comm];rfl

theorem smooth_rise {f : Space (p+1)→ℝ} {m : ℕ} {t : ℝ}
    (h : ∀ᶠ s in 𝓝 t,∀v,cube v → DifferentiableAt ℝ f (Local.put s v) ∧
      ∀i,ContDiffAt ℝ m (delta i f) (Local.put s v)) :
    ∀ v,cube v → ContDiffAt ℝ (m+1:ℕ) f (Local.put t v) := by
  obtain ⟨a,c,ht,T⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  let S : Set (Space (p+1)) := {w | w 0 ∈ Ioo a c ∧ cube (Fin.tail w)}
  have op : IsOpen S := (isOpen_Ioo.preimage (continuous_apply 0)).inter
    ((cube_open p).preimage (continuous_pi fun j => continuous_apply (j.succ : Fin (p+1))))
  have hh (z) (hz : z ∈ S) : DifferentiableAt ℝ f z ∧ ∀i,ContDiffAt ℝ m (delta i f) z := by
    simpa only [put_tail] using (T hz.1 _ hz.2)
  have hs (i) : ContDiffOn ℝ m (delta i f) S := fun z hz => ((hh z hz).2 i).contDiffWithinAt
  have fn : ContDiffOn ℝ (m+1:ℕ) f S := by
    change ContDiffOn ℝ ((m:WithTop ℕ∞)+1) f S
    rw [contDiffOn_succ_iff_fderiv_of_isOpen op]
    refine ⟨fun z hz => (hh z hz).1.differentiableWithinAt,by simp,?_⟩
    apply ContDiffOn.congr (f := grad f) _ (fun z hz => fderiv_as_grad (hh z hz).1)
    exact ContDiffOn.sum fun i _ => (hs i).smul_const _
  intro v hv
  exact fn.contDiffAt (op.mem_nhds (show Local.put t v ∈ S from ⟨ht,hv⟩))

/-- Generic parameter smoothness with a whole transverse cube, not only a
dense open subset of the product. At the finitely many exceptional times
the original full lower-dimensional slice can be handled separately. -/
theorem joint_smooth [Fintype I] (un : Scalar b) {f : (I→ℝ)→Space (p+1)→ℝ}
    (hf : SurfaceCount.SliceGraph b f) (m : ℕ) :
    Away (fun x t => unit t → LocalTable (6*m+3) (f x) t →
      ∀v,cube v → ContDiffAt ℝ m (f x) (Local.put t v)) := by
  induction m generalizing f with
  | zero =>
    obtain ⟨K,H⟩ := away_near (local_diff un hf)
    refine ⟨K,fun x => ?_⟩
    obtain ⟨s,hs,E⟩ := H x
    refine ⟨s,hs,fun t ht hu hh v hv => ?_⟩
    have near : ∀ᶠ s in 𝓝 t,∀y,cube y → DifferentiableAt ℝ (f x) (Local.put s y) := by
      filter_upwards [E t ht,local_eventually hh,isOpen_Ioo.mem_nhds hu] with s h hT hu
      exact h hu hT
    obtain ⟨a,c,hac,T⟩ := mem_nhds_iff_exists_Ioo_subset.mp near
    let S : Set (Space (p+1)) := {w | w 0 ∈ Ioo a c ∧ cube (Fin.tail w)}
    have op : IsOpen S := (isOpen_Ioo.preimage (continuous_apply 0)).inter
      ((cube_open p).preimage (continuous_pi fun j => continuous_apply (j.succ : Fin (p+1))))
    refine contDiffAt_zero.mpr ⟨S,op.mem_nhds (show Local.put t v ∈ S from ⟨hac,hv⟩),?_⟩
    intro z hz
    have d : DifferentiableAt ℝ (f x) z := by simpa only [put_tail] using (T hz.1 _ hz.2)
    exact d.continuousAt.continuousWithinAt
  | succ m ih =>
    let k := 6*m+3
    have child (i : Fin (p+1)) := ih (f := fun x => delta i (f x)) (deltaForm hf i)
    have step := horizontal_step un hf k
    obtain ⟨K,H⟩ := away_near (((local_diff un hf).both step).both (Away.all child))
    refine ⟨K,fun x => ?_⟩
    obtain ⟨s,hs,E⟩ := H x
    refine ⟨s,hs,fun t ht hu hy => ?_⟩
    apply smooth_rise
    filter_upwards [E t ht,local_eventually hy,isOpen_Ioo.mem_nhds hu] with s h hg hs
    obtain ⟨⟨d,sw⟩,kids⟩ := h
    intro v hv
    refine ⟨d hs (local_mono hg (by omega)) v hv,fun i => ?_⟩
    apply kids i hs _ v hv
    cases i using Fin.cases with
    | zero => exact sw hs (local_mono hg (by dsimp [k];omega))
    | succ i => exact tail_local (local_mono hg (by omega)) i
end EAC.ResultI.Count.HP.Uniform.FibreJoint14
end
