module
public import TransverseTaylor14
@[expose] public section
noncomputable section
open Set Filter Topology Metric Asymptotics
namespace EAC.ResultI.Count.HP.Uniform.FibreJoint14
open Geo SurfaceCount SurfaceSigns Product14 Generic14 Trace14 Capture14 ManyCapture14
variable {p : ℕ}
theorem near_diff {E L : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup L]
    [NormedSpace ℝ L] {f A : E → ℝ} {q : E → L} {z : E} {err : E → ℝ}
    (eqv : f z = A z) (q0 : q z = 0) (qdiff : DifferentiableAt ℝ q z) (Adiff : DifferentiableAt ℝ A z)
    (lim : Tendsto err (𝓝 z) (𝓝 0))
    (bound : ∀ᶠ v in 𝓝 z, |f v-A v| ≤ err v * ‖q v‖) : DifferentiableAt ℝ f z := by
  have small : (fun v => f v-A v) =o[𝓝 z] q := by
    rw [isLittleO_iff];intro ε he
    filter_upwards [bound,lim.eventually (gt_mem_nhds he)] with v hv hv'
    exact hv.trans (mul_le_mul_of_nonneg_right hv'.le (norm_nonneg _))
  have Q : q =O[𝓝 z] (fun v => v-z) := by simpa only [q0,sub_zero] using qdiff.isBigO_sub
  have R : HasFDerivAt (fun v => f v-A v) (0 : E →L[ℝ] ℝ) z := by
    rw [hasFDerivAt_iff_isLittleO]
    simpa only [eqv,sub_self,sub_zero,ContinuousLinearMap.zero_apply] using small.trans_isBigO Q
  convert R.differentiableAt.add Adiff using 1
  ext v;simp

theorem track_diff {f : Space (p+1) → ℝ} {g : ℝ → Space p} {t C : ℝ}
    {a : ℝ → Space p} (hC : 0≤C) (hg : DifferentiableAt ℝ g t)
    (hf : DifferentiableAt ℝ (fun s => f (Local.put s (g s))) t)
    (ha : ∀ j, ContinuousAt (fun s => a s j) t)
    (H : ∀ᶠ v in 𝓝 (Local.put t (g t)),
      |f v-f (Local.put (v 0) (g (v 0)))- ∑ j,(v j.succ - g (v 0) j)*a (v 0) j|
        ≤ C*‖Fin.tail v-g (v 0)‖^2) : DifferentiableAt ℝ f (Local.put t (g t)) := by
  let z := Local.put t (g t)
  let q (v : Space (p+1)) : Space p := Fin.tail v-g (v 0)
  let a0 := a t
  let s (v : Space (p+1)) := f (Local.put (v 0) (g (v 0)))
  let A (v : Space (p+1)) := s v + ∑ j,q v j*a0 j
  let err (v : Space (p+1)) := C*‖q v‖ + ∑ j,|a (v 0) j-a0 j|
  have fstD : DifferentiableAt ℝ (fun v : Space (p+1) => v 0) z := differentiableAt_apply ..
  have tailD : DifferentiableAt ℝ (fun v : Space (p+1) => Fin.tail v) z :=
    differentiableAt_pi.mpr fun i => differentiableAt_apply (i.succ : Fin (p+1)) ..
  have qd : DifferentiableAt ℝ q z := tailD.sub (hg.comp z fstD)
  have eq0 : q z = 0 := by simp [q,z,Local.put]
  have As : DifferentiableAt ℝ s z := DifferentiableAt.comp (g := fun s => f (Local.put s (g s))) z hf fstD
  have Ad : DifferentiableAt ℝ A z := As.add (DifferentiableAt.fun_sum fun j _ =>
    (differentiableAt_pi.mp qd j).mul_const _)
  have sa (l : Finset (Fin p)) : ContinuousAt (fun v : Space (p+1) => ∑j∈l, |a (v 0) j-a0 j|) z := by
    induction l using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (continuousAt_const (y:=0))
    | insert i l hi ih =>
      simp only [Finset.sum_insert hi]
      apply ContinuousAt.add _ ih
      exact (((ha i).comp (f := fun v : Space (p+1) => v 0) fstD.continuousAt).sub continuousAt_const).abs
  have elim : ContinuousAt err z := (continuousAt_const.mul qd.continuousAt.norm).add (sa Finset.univ)
  apply near_diff (A := A) (q := q) (err := err) (by simp [A,s,z,eq0,q,Local.put])
    eq0 qd Ad (by simpa only [err,eq0,norm_zero,mul_zero,a0,show z 0=t from rfl,
      sub_self,abs_zero,Finset.sum_const_zero,add_zero] using elim.tendsto) ?_
  filter_upwards [H] with v hv
  let d := fun j => q v j*(a (v 0) j-a0 j)
  have ds : |∑ j,d j| ≤ (∑ j, |a (v 0) j-a0 j|)*‖q v‖ := by
    rw [Finset.sum_mul]
    apply (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum (fun i _ => ?_))
    rw [show |d i| = |q v i| * |a (v 0) i-a0 i| from abs_mul ..,mul_comm]
    exact mul_le_mul_of_nonneg_left (by simpa using norm_le_pi_norm (q v) i) (abs_nonneg _)
  let R := f v-s v - ∑ j,q v j*a (v 0) j
  have er : f v-A v = R + ∑ j,d j := by
    simp only [A,R,d,mul_sub,Finset.sum_sub_distrib];ring
  rw [er]
  apply (abs_add_le ..).trans
  have hq : |R| ≤ C*‖q v‖^2 := hv
  exact (add_le_add hq ds).trans_eq (by dsimp [err];ring)
end EAC.ResultI.Count.HP.Uniform.FibreJoint14
end
