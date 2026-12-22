module
public import StrictDefinableAngle15
public import StrictO1Support15
@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics
open scoped Asymptotics
namespace EAC.ResultI.Phase15
open StrictCone.Freeze15 Return14
variable {d a n q m N:ℕ}

theorem record_log_order (A u:Vec (d+1)→ℂ) (c:ℤ) (x:Vec (d+1)) (O1:OrderUnit A x c u)
    (p:ℝ→Vec (d+1)) (lim:Tendsto p atTop (𝓝 x)) (time:∀ᶠ t:ℝ in atTop,p t 0=(t:ℂ)⁻¹) :
    Tendsto (fun t=>Real.log ‖A (p t)‖+(c:ℝ)*Real.log t) atTop (𝓝 (Real.log ‖u x‖)) := by
  have lead:=((Real.continuousAt_log (norm_ne_zero_iff.mpr O1.2.1)).tendsto.comp ((O1.1.continuousAt.tendsto.comp lim).norm))
  apply lead.congr'
  filter_upwards [lim.eventually O1.2.2,lim.eventually (O1.1.continuousAt.eventually_ne O1.2.1),time,eventually_gt_atTop (0:ℝ)] with t eq unit ts tp
  have nr:(t:ℂ)≠0:=Complex.ofReal_ne_zero.mpr tp.ne'
  have pp:p t 0≠0:=ts.trans_ne (inv_ne_zero nr)
  change Real.log ‖u (p t)‖=_
  rw [eq pp,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr (zpow_ne_zero _ pp)) (norm_ne_zero_iff.mpr unit),
    norm_zpow,Real.log_zpow,ts,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos tp,Real.log_inv]
  ring

theorem bigO_log_of_offset (v:ℝ→ℝ) (k c:ℝ)
    (limit:Tendsto (fun t=>v t-k*Real.log t) atTop (𝓝 c)) :v=O[atTop] Real.log := by
  have one:(fun _:ℝ=>(1:ℝ))=O[atTop] Real.log:=by
    apply IsBigO.of_bound 1
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1] with t ht
    simpa only [norm_one,one_mul,Real.norm_eq_abs] using ht.trans (le_abs_self _)
  have off:=(limit.isBigO_one ℝ).trans one
  have lin:=(isBigO_refl Real.log atTop).const_mul_left k
  exact (off.add lin).congr_left (fun t=>by simp)

/-- For any two surviving positions, their frozen projective ratio has finite nonzero
limit. Thus the real character difference has an ACTUAL affine logarithmic asymptotic,
rather than an assumed logarithmic bound. Signed poles of the two coefficients are allowed. -/
theorem surviving_pair_log (f g u v:Vec (d+1)→ℂ) (x:Vec (d+1)) (i j:ℤ)
    (F:OrderUnit f x i u) (G:OrderUnit g x j v) (p:ℝ→Vec (d+1)) (lim:Tendsto p atTop (𝓝 x))
    (time:∀ᶠ t:ℝ in atTop,p t 0=(t:ℂ)⁻¹) (a b:ℝ→ℂ) (s:ℂ) (ns:s≠0)
    (survive:Tendsto (fun t=>f (p t)*Complex.exp (a t)/(g (p t)*Complex.exp (b t))) atTop (𝓝 s)) :
    Tendsto (fun t=>(a t).re-(b t).re-((i:ℝ)-(j:ℝ))*Real.log t) atTop
       (𝓝 (Real.log ‖s‖-Real.log ‖u x‖+Real.log ‖v x‖)) ∧ (fun t=>(a t).re-(b t).re)=O[atTop] Real.log := by
  have L:= (Real.continuousAt_log (norm_ne_zero_iff.mpr ns)).tendsto.comp survive.norm
  have f':=record_log_order f u i x F p lim time
  have g':=record_log_order g v j x G p lim time
  have out:=((L.sub f').add g').congr' (f₂:=fun t=>(a t).re-(b t).re-((i:ℝ)-(j:ℝ))*Real.log t) ?_
  · exact ⟨out,bigO_log_of_offset _ _ _ out⟩
  filter_upwards [lim.eventually F.nonzero_punctured,lim.eventually G.nonzero_punctured,time,eventually_gt_atTop (0:ℝ)] with t nf ng ts tp
  have nz:p t 0≠0:=ts.trans_ne (inv_ne_zero (Complex.ofReal_ne_zero.mpr tp.ne'))
  change Real.log ‖f (p t)*Complex.exp (a t)/(g (p t)*Complex.exp (b t))‖-_+_=_
  rw [norm_div,Real.log_div (norm_ne_zero_iff.mpr (mul_ne_zero (nf nz) (Complex.exp_ne_zero _))) (norm_ne_zero_iff.mpr (mul_ne_zero (ng nz) (Complex.exp_ne_zero _))),
    norm_mul,norm_mul,Complex.norm_exp,Complex.norm_exp,
    Real.log_mul (norm_ne_zero_iff.mpr (nf nz)) (Real.exp_ne_zero _),
    Real.log_mul (norm_ne_zero_iff.mpr (ng nz)) (Real.exp_ne_zero _),Real.log_exp,Real.log_exp]
  ring
end EAC.ResultI.Phase15
end
