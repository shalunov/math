module
public import StrictTiedCell15
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Phase15
open Count.HP Return14 StrictCone.Freeze15
variable {d n k:ℕ} {B:Set (Vec k)}
/-- A nonidentically zero coefficient whose normalized record vanishes has
relative logarithmic score tending to minus infinity, not merely nonpositive. -/
theorem losing_pair_log (f g u v:Vec (d+1)→ℂ) (x:Vec (d+1)) (i j:ℤ)
    (F:OrderUnit f x i u) (G:OrderUnit g x j v) (p:ℝ→Vec (d+1)) (lim:Tendsto p atTop (𝓝 x))
    (time:∀ᶠ t:ℝ in atTop,p t 0=(t:ℂ)⁻¹) (a b:ℝ→ℂ)
    (loss:Tendsto (fun t=>f (p t)*Complex.exp (a t)/(g (p t)*Complex.exp (b t))) atTop (𝓝 0)) :
    Tendsto (fun t=>(a t).re-(b t).re-((i:ℝ)-(j:ℝ))*Real.log t) atTop atBot:=by
  let ratio (t:ℝ):=f (p t)*Complex.exp (a t)/(g (p t)*Complex.exp (b t))
  have pos:∀ᶠ t in atTop,0<‖ratio t‖:=by
    filter_upwards [lim.eventually F.nonzero_punctured,lim.eventually G.nonzero_punctured,time,eventually_gt_atTop (0:ℝ)] with t nf ng ts tp
    have nz:p t 0≠0:=ts.trans_ne (inv_ne_zero (Complex.ofReal_ne_zero.mpr tp.ne'))
    exact norm_pos_iff.mpr (div_ne_zero (mul_ne_zero (nf nz) (Complex.exp_ne_zero _)) (mul_ne_zero (ng nz) (Complex.exp_ne_zero _)))
  have l0:Tendsto (fun t=>‖ratio t‖) atTop (𝓝[>] 0):=tendsto_nhdsWithin_iff.mpr ⟨by simpa [ratio] using loss.norm,pos⟩
  have lose:=Real.tendsto_log_nhdsGT_zero.comp l0
  have ff:=record_log_order f u i x F p lim time
  have gg:=record_log_order g v j x G p lim time
  let off (t:ℝ):= Real.log ‖ratio t‖-(Real.log ‖f (p t)‖+(i:ℝ)*Real.log t)+(Real.log ‖g (p t)‖+(j:ℝ)*Real.log t)
  have o:Tendsto off atTop atBot:=by
    refine tendsto_atBot.mpr fun z=>?_
    filter_upwards [lose.eventually_lt_atBot (z+Real.log ‖u x‖-Real.log ‖v x‖-2),
      ff.eventually (lt_mem_nhds (show Real.log ‖u x‖-1<Real.log ‖u x‖ by linarith)),
      gg.eventually (gt_mem_nhds (show Real.log ‖v x‖<Real.log ‖v x‖+1 by linarith))] with t el ef eg
    change Real.log ‖ratio t‖<_ at el
    change Real.log ‖u x‖-1<_ at ef
    change _<Real.log ‖v x‖+1 at eg
    dsimp only [off];linarith
  apply o.congr'
  filter_upwards [lim.eventually F.nonzero_punctured,lim.eventually G.nonzero_punctured,time,eventually_gt_atTop (0:ℝ)] with t nf ng ts tp
  have nz:p t 0≠0:=ts.trans_ne (inv_ne_zero (Complex.ofReal_ne_zero.mpr tp.ne'))
  change Real.log ‖f (p t)*Complex.exp (a t)/(g (p t)*Complex.exp (b t))‖-_+_=_
  rw [norm_div,Real.log_div (norm_ne_zero_iff.mpr (mul_ne_zero (nf nz) (Complex.exp_ne_zero _))) (norm_ne_zero_iff.mpr (mul_ne_zero (ng nz) (Complex.exp_ne_zero _))),
    norm_mul,norm_mul,Complex.norm_exp,Complex.norm_exp,
    Real.log_mul (norm_ne_zero_iff.mpr (nf nz)) (Real.exp_ne_zero _),
    Real.log_mul (norm_ne_zero_iff.mpr (ng nz)) (Real.exp_ne_zero _),Real.log_exp,Real.log_exp]
  ring

def FrozenBank.slope {τ:Vec (d+1)→CoordRing B→ₐ[ℂ]ℂ} {x p} {L:ℝ→Vec (n+1)} (C:FrozenBank B n τ x p L) (i:Fin C.data.m):ℤ:=C.order i-C.order C.pivot

theorem FrozenBank.profile {τ:Vec (d+1)→CoordRing B→ₐ[ℂ]ℂ} {x p} {L:ℝ→Vec (n+1)} (C:FrozenBank B n τ x p L)
    (lim:Tendsto p atTop (𝓝 x)) (time:∀ᶠ t:ℝ in atTop,p t 0=(t:ℂ)⁻¹) (i:Fin C.data.m) (live:C.data.A i≠0):
    let gap:=fun t:ℝ=>scalarPhase (C.diff i) (fun j=>(L t j).re)-(C.slope i:ℝ)*Real.log t
    (C.s i≠0→∃z:ℝ,Tendsto gap atTop (𝓝 z)) ∧ (C.s i=0→Tendsto gap atTop atBot):=by
  have co:=tendsto_pi_nhds.mp C.limit i
  simp only [ratio,exp_scaled,ChowData.coeffs] at co
  have eq (t:ℝ):scalarPhase (C.diff i) (fun j=>(L t j).re)=(weightForm C.data.w i (L t)).re-(weightForm C.data.w C.pivot (L t)).re:=by
    rw [←real_lin];simp [FrozenBank.diff,lin,weightForm,sub_mul,Finset.sum_sub_distrib]
  dsimp only
  simp_rw [eq,FrozenBank.slope,Int.cast_sub]
  constructor
  · intro ne
    exact ⟨_,(surviving_pair_log _ _ _ _ x _ _ (C.O1.2 i live) (C.O1.2 _ C.live) p lim time _ _ _ ne co).1⟩
  · intro zero
    rw [zero] at co
    exact losing_pair_log _ _ _ _ x _ _ (C.O1.2 i live) (C.O1.2 _ C.live) p lim time _ _ co
end EAC.ResultI.Phase15
end
