module
public import OrdinaryPositiveCounts16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Polynomial
open scoped Classical
namespace EAC.ResultI.StrictCone.Newton16
/-- One factor outside a buffered logarithmic annulus differs, on every
intersection circle, from its tropical monomial by at most log 2. -/
theorem log_far (z r:ℂ) (zp:z≠0) (far:2*‖r‖≤‖z‖ ∨ 2*‖z‖≤‖r‖):
    z-r≠0 ∧ |Real.log ‖z-r‖-Real.log (max ‖z‖ ‖r‖)|≤Real.log 2:=by
  let M:=max ‖z‖ ‖r‖
  have mp:0<M:=(norm_pos_iff.mpr zp).trans_le (le_max_left ..)
  have upper:‖z-r‖≤M*2:=by linarith [norm_sub_le z r,show ‖z‖≤M from le_max_left ..,show ‖r‖≤M from le_max_right ..]
  have lower:M≤‖z-r‖*2:=by
    rcases far with lo|hi
    · rw [show M=‖z‖ from max_eq_left (by linarith [norm_nonneg r])]
      linarith [norm_sub_norm_le z r]
    rw [show M=‖r‖ from max_eq_right (by linarith [norm_nonneg z])]
    linarith [norm_sub_norm_le r z,norm_sub_rev r z]
  have np:0<‖z-r‖:=by linarith
  have q:=Real.log_le_log np upper;have p:=Real.log_le_log mp lower
  rw [Real.log_mul mp.ne' (by norm_num)] at q
  rw [Real.log_mul np.ne' (by norm_num)] at p
  exact ⟨norm_pos_iff.mp np,abs_le.mpr ⟨by change -Real.log 2≤Real.log ‖z-r‖-Real.log M;linarith,by change Real.log ‖z-r‖-Real.log M≤_;linarith⟩⟩

def bend (f:ℂ→ℝ) (x y z:ℂ):ℝ:=f x+f z-2*f y
theorem bend_add (f g:ℂ→ℝ) (x y z):bend (fun v=>f v+g v) x y z=bend f x y z+bend g x y z:=by unfold bend;ring
theorem bend_sub (f g:ℂ→ℝ) (x y z):bend (fun v=>f v-g v) x y z=bend f x y z-bend g x y z:=by unfold bend;ring
theorem bend_factor (x y z r:ℂ) (xp:x≠0) (xy:‖x‖≤‖y‖) (yz:‖y‖≤‖z‖)
    (equal:Real.log ‖x‖+Real.log ‖z‖=2*Real.log ‖y‖)
    (off:2*‖r‖≤‖x‖ ∨ 2*‖z‖≤‖r‖):
    |bend (fun v=>Real.log ‖v-r‖) x y z|≤4*Real.log 2:=by
  have yp:=norm_pos_iff.mp ((norm_pos_iff.mpr xp).trans_le xy)
  have zp:=norm_pos_iff.mp ((norm_pos_iff.mpr yp).trans_le yz)
  have one {w:ℂ} (wn:w≠0)(lo:‖x‖≤‖w‖)(hi:‖w‖≤‖z‖):
      |Real.log ‖w-r‖-Real.log (max ‖w‖ ‖r‖)|≤Real.log 2:=
    (log_far w r wn (off.imp (fun h=>h.trans lo) (fun h=>(by linarith : 2*‖w‖≤‖r‖)))).2
  obtain ⟨a,b⟩:=abs_le.mp (one xp le_rfl (xy.trans yz))
  obtain ⟨c,d⟩:=abs_le.mp (one yp xy yz)
  obtain ⟨e,f⟩:=abs_le.mp (one zp (xy.trans yz) le_rfl)
  rcases off with lo|hi
  · have l:‖r‖≤‖x‖:=by linarith [norm_nonneg r]
    simp only [max_eq_left l,max_eq_left (l.trans xy),max_eq_left ((l.trans xy).trans yz)] at *
    unfold bend;exact abs_le.mpr ⟨by linarith,by linarith⟩
  have g:‖z‖≤‖r‖:=by linarith [norm_nonneg z]
  simp only [max_eq_right g,max_eq_right (yz.trans g),max_eq_right (xy.trans (yz.trans g))] at *
  unfold bend;exact abs_le.mpr ⟨by linarith,by linarith⟩
end EAC.ResultI.StrictCone.Newton16
end
