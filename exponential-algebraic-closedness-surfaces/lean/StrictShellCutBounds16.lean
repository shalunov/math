module
public import StrictShellCutBase16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff
namespace EAC.ResultI.Weighted15.Shell16
theorem trunc_bounds {g:ℝ→ℝ}(tg:ShellTest g):
    ∃K D:ℝ,(∀k y,‖truncated g k y‖≤K) ∧ ∀k y,y≤0→‖deriv (truncated g k) y‖≤D:=by
  obtain ⟨sm,⟨K,bg⟩,t,left⟩:=tg
  have dc:=sm.continuous_deriv (by simp)
  have de (x:ℝ) (h:x<t):deriv g x=0:=by
    have eq:g =ᶠ[𝓝 x] (fun _=>g t):=(eventually_lt_nhds h).mono fun y hy=>left y hy.le
    rw [eq.deriv_eq];simp
  obtain ⟨D,bd⟩:=shell_left_bound dc (t:=t-1) (fun x hx=>by rw [de x (by linarith),de (t-1) (by linarith)])
  obtain ⟨P,bp⟩:=compact_phi.deriv.exists_bound_of_continuous (smooth_phi.continuous_deriv (by simp))
  have neK:0≤K:=(abs_nonneg _).trans (bg 0)
  have neP:0≤P:=(norm_nonneg _).trans (bp 0)
  have inner(k)(y:ℝ):HasDerivAt (fun z=>phi (eps k*z)) (deriv (phi:ℝ→ℝ) (eps k*y)*eps k) y:=
    (smooth_phi.differentiable (by simp) _).hasDerivAt.comp y (by simpa using (hasDerivAt_id y).const_mul (eps k))
  have gg(k)(y:ℝ):deriv (truncated g k) y=deriv (phi:ℝ→ℝ) (eps k*y)*eps k*g y+phi (eps k*y)*deriv g y:=
    ((inner k y).mul ((sm.differentiable (by simp) y).hasDerivAt)).deriv
  have size(k)(y:ℝ):‖truncated g k y‖≤K:=by 
    change |phi (eps k*y)*g y|≤K;rw [abs_mul,abs_of_nonneg (phi_nonneg _)]
    exact (mul_le_mul_of_nonneg_right (phi_one _) (abs_nonneg _)).trans (by simpa using bg y)
  have dsize(k)(y:ℝ)(hy:y≤0):‖deriv (truncated g k) y‖≤P*K+D:=by
    rw [gg];apply (norm_add_le _ _).trans;rw [norm_mul,norm_mul,norm_mul,Real.norm_eq_abs (eps k),abs_of_pos (eps_pos k),Real.norm_eq_abs (phi _),abs_of_nonneg (phi_nonneg _)]
    have hp:‖deriv phi (eps k*y)‖*eps k≤P:=by simpa using mul_le_mul (bp (eps k*y)) (eps_le k) (eps_pos k).le neP
    exact add_le_add (mul_le_mul hp (bg _) (norm_nonneg _) neP)
      (by simpa using mul_le_mul (phi_one (eps k*y)) (bd y hy) (abs_nonneg (deriv g y)) zero_le_one)
  exact ⟨K,P*K+D,size,dsize⟩
end EAC.ResultI.Weighted15.Shell16
end
