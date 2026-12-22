module
public import OrdinaryAnnularCancel16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Polynomial
open scoped Classical
namespace EAC.ResultI.StrictCone.Newton16
def annulus (x z:ℂ):Set ℂ:={v|‖x‖<2*‖v‖ ∧ ‖v‖<2*‖z‖}
def ratioLog (P Q:ℂ[X]) (w:ℂ):ℝ:=Real.log ‖P.eval w/Q.eval w‖
/-- A rational function may be given by a presentation with artificial
poles, zeros and base factors. Uniform upper and lower bounds on the punctured
annulus force logarithmic affineness up to an absolute degree-only error;
all three evaluation angles can be chosen independently. -/
theorem annular_bound (P Q:ℂ[X]) (pn:P≠0)(qn:Q≠0)
    (x y z:ℂ) (xp:x≠0) (xy:‖x‖≤‖y‖) (yz:‖y‖≤‖z‖)
    (eq:Real.log ‖x‖+Real.log ‖z‖=2*Real.log ‖y‖)
    (qx:Q.eval x≠0) (qy:Q.eval y≠0) (qz:Q.eval z≠0)
    (E:Set ℂ) (ef:E.Finite) (L H:ℝ) (lp:0<L)
    (band:∀w∈annulus x z,w∉E→L*‖Q.eval w‖≤‖P.eval w‖ ∧ ‖P.eval w‖≤H*‖Q.eval w‖):
    |bend (ratioLog P Q) x y z|≤((P.natDegree:ℝ)+Q.natDegree)*(4*Real.log 2):=by
  have ao:IsOpen (annulus x z):=(isOpen_lt continuous_const (continuous_const.mul continuous_norm)).inter (isOpen_lt continuous_norm continuous_const)
  obtain ⟨R,p,q,rn,pa,qa,a,b,pd,qd,live⟩:=reduced_live P Q pn qn _ _ ao ef L H lp band
  have sep {w:ℂ}(dead:w∉annulus x z):2*‖w‖≤‖x‖ ∨ 2*‖z‖≤‖w‖:=by
    change ¬(‖x‖<2*‖w‖ ∧ ‖w‖<2*‖z‖) at dead;by_cases e:2*‖w‖≤‖x‖;exact Or.inl e;exact Or.inr (le_of_not_gt (fun h=>dead ⟨lt_of_not_ge e,h⟩))
  obtain ⟨np,pb⟩:=bend_poly p pa x y z xp xy yz eq (fun w d=>sep (fun wA=>(live _ wA).1 d))
  obtain ⟨nq,qb⟩:=bend_poly q qa x y z xp xy yz eq (fun w d=>sep (fun wA=>(live _ wA).2 d))
  have red {w:ℂ}(raw:Q.eval w≠0)(lo:‖x‖≤‖w‖)(hi:‖w‖≤‖z‖):ratioLog P Q w=Real.log ‖p.eval w‖-Real.log ‖q.eval w‖:=by
    rw [b,eval_mul] at raw
    unfold ratioLog;rw [a,b,eval_mul,eval_mul,mul_div_mul_left _ _ (left_ne_zero_of_mul raw),norm_div,Real.log_div (norm_ne_zero_iff.mpr (np _ lo hi)) (norm_ne_zero_iff.mpr (nq _ lo hi))]
  have e:bend (ratioLog P Q) x y z=bend (fun w=>Real.log ‖p.eval w‖) x y z-bend (fun w=>Real.log ‖q.eval w‖) x y z:=by
    simp only [bend];rw [red qx le_rfl (xy.trans yz),red qy xy yz,red qz (xy.trans yz) le_rfl];ring
  have hp:0≤4*Real.log 2:=by positivity
  rw [e];apply (abs_sub _ _).trans
  exact (add_le_add pb qb).trans (by rw [←add_mul];exact mul_le_mul_of_nonneg_right (add_le_add (by exact_mod_cast pd) (by exact_mod_cast qd)) hp)
end EAC.ResultI.StrictCone.Newton16
end
