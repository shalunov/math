module
public import IU1183Motion
import Mathlib.Topology.MetricSpace.Contracting
@[expose] public section
open Set Function Topology TopologicalSpace Filter Metric
open scoped Cardinal lp
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
universe w u v
set_option maxHeartbeats 1200000

open scoped NNReal
namespace Tube
variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Y : Type u} [TopologicalSpace Y]

private def bump (x : E) := max (1 - ‖x‖ / 2) 0

omit [TopologicalSpace Y] in
private theorem contracting (p : Y × E) (b : Y → E) (hb : ∀ y, ‖b y‖ = 1) :
    ContractingWith (1/2) (fun x => p.2 - bump x • b p.1) := by
  refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [dist_eq_norm,sub_sub_sub_cancel_left,← sub_smul,norm_smul,Real.norm_eq_abs,
    hb,mul_one]
  have h := abs_max_sub_max_le_abs (1-‖y‖/2) (1-‖x‖/2) 0
  rw [show 1 - ‖y‖/2 - (1-‖x‖/2) = (‖x‖-‖y‖)/2 by ring,abs_div,
    abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  unfold bump
  push_cast
  linarith [abs_norm_sub_norm_le x y,dist_eq_norm x y]

/-- A shear that writes a unit code onto the zero section and is exactly
stationary outside radius two. The inverse is a continuous family of
fixed points with a common contraction bound. -/
theorem bounded_shear [CompleteSpace E] (b : Y → E) (hc : Continuous b)
    (hb : ∀ y, ‖b y‖ = 1) :
    ∃ T : (Y × E) ≃ₜ (Y × E), (∀ p, (T p).1 = p.1) ∧
      (∀ y, T (y,0) = (y,b y)) ∧ ∀ p, 2 ≤ ‖p.2‖ → T p = p := by
  let F (p : Y × E) (x : E) := p.2 - bump x • b p.1
  have hF (p : Y × E) : ContractingWith (1/2) (F p) := contracting p b hb
  let u (p : Y × E) := ContractingWith.fixedPoint (F p) (hF p)
  have hu (p) : F p (u p) = u p := (hF p).fixedPoint_isFixedPt
  have cu : Continuous u := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    have cq : Continuous (fun q => F q (u p)) :=
      continuous_snd.sub (continuous_const.smul (hc.comp continuous_fst))
    have lim : Tendsto (fun q => dist (u p) (F q (u p)) / (1 - ((1/2 : ℝ≥0) : ℝ)))
        (𝓝 p) (𝓝 0) := by
      have h := (((continuous_const (y := u p)).dist cq).div_const (1 - ((1/2 : ℝ≥0) : ℝ))).tendsto p
      simpa only [hu,dist_self,zero_div] using h
    rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
      (fun _ => dist_nonneg) (fun q => (dist_comm (u q) (u p)).trans_le
        ((hF q).dist_fixedPoint_le (u p)))
  let T : (Y × E) ≃ₜ (Y × E) :=
    { toFun := fun p => (p.1,p.2 + bump p.2 • b p.1)
      invFun := fun p => (p.1,u p)
      left_inv := by
        intro p
        refine Prod.ext rfl (Eq.symm ((hF _).fixedPoint_unique ?_))
        exact add_sub_cancel_right _ _
      right_inv := by
        intro p
        refine Prod.ext rfl ?_
        have h : p.2 - bump (u p) • b p.1 = u p := hu p
        exact (eq_add_of_sub_eq h).symm
      continuous_toFun := by
        unfold bump
        fun_prop
      continuous_invFun := continuous_fst.prodMk cu }
  refine ⟨T,fun _ => rfl,fun y => ?_,fun p hp => ?_⟩
  · change (y,(0:E) + bump 0 • b y) = _
    simp [bump]
  · have hz : bump p.2 = 0 := max_eq_right (by linarith)
    change (p.1,p.2 + bump p.2 • b p.1) = p
    rw [hz,zero_smul,add_zero]

#print axioms bounded_shear
end Tube
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end

