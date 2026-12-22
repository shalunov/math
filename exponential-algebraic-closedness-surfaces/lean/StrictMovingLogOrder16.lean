module
public import StrictFaceMultisection16
public import StrictValuedMultisection16
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.Phase15
open StrictCone.Freeze15
variable {d:ℕ}
/-- A signed Laurent order on any moving slice yields a bounded additive
error on logarithmic scale, with the sign appropriate to time exp(-t). -/
theorem order_log_bound {f u:Vec (d+1)→ℂ} {x:Vec (d+1)} {k:ℤ} (o:OrderUnit f x k u)
    (p:ℕ→Vec (d+1)) (t:ℕ→ℝ) (lim:Tendsto p atTop (𝓝 x))
    (clock:∀ᶠ j in atTop,p j 0=(Real.exp (-t j):ℂ)):
    ∃C:ℝ,0≤C∧∀ᶠ j in atTop,f (p j)≠0 ∧ |Real.log ‖f (p j)‖-t j*((-k:ℤ):ℝ)|≤C:=by
  have limit:Tendsto (fun j=>Real.log ‖u (p j)‖) atTop (𝓝 (Real.log ‖u x‖)):=
    (o.1.continuousAt.tendsto.comp lim).norm.log (norm_ne_zero_iff.mpr o.2.1)
  let C:=|Real.log ‖u x‖|+1
  refine ⟨C,by dsimp [C];positivity,?_⟩
  have control:∀ᶠ j in atTop,|Real.log ‖u (p j)‖|<C:=limit.abs.eventually_lt_const (by dsimp [C];linarith)
  filter_upwards [lim.eventually o.2.2,clock,control,lim.eventually (o.1.continuousAt.eventually_ne o.2.1)] with j eq clk b un
  have pos:0<Real.exp (-t j):=Real.exp_pos _
  have pn:p j 0≠0:=clk.trans_ne (Complex.ofReal_ne_zero.mpr pos.ne')
  have en:=eq pn
  refine ⟨en.trans_ne (mul_ne_zero (zpow_ne_zero _ pn) un),?_⟩
  rw [en,clk,norm_mul,norm_zpow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos,
    Real.log_mul (zpow_ne_zero _ pos.ne') (norm_ne_zero_iff.mpr un),Real.log_zpow,Real.log_exp,Int.cast_neg]
  convert b.le using 2 <;> ring
end EAC.ResultI.Phase15
end

