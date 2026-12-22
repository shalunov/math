module
public import WeightedTimeRowVariation15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical
namespace EAC.ResultI.Weighted15

/-- Checking positivity on the countable bank of rational complex rows
suffices for the exact Hermitian two-by-two minor bound. -/
theorem minor_of_rat_quadratic (a b:ℝ) (z:ℂ) (bp:0≤b)
    (h:∀u v:ℚ,0≤a+((u:ℝ)^2+(v:ℝ)^2)*b+2*((u:ℝ)*z.re+(v:ℝ)*z.im)):
    ‖z‖^2≤a*b:=by
  let F:=fun u v:ℝ=>a+(u^2+v^2)*b+2*(u*z.re+v*z.im)
  have H (u v:ℝ):0≤F u v:=by
    refine Rat.denseRange_cast.induction_on u (isClosed_le continuous_const (by dsimp [F];fun_prop)) ?_
    intro r
    refine Rat.denseRange_cast.induction_on v (isClosed_le continuous_const (by dsimp [F];fun_prop)) ?_
    intro s;exact h r s
  rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  rcases eq_or_lt_of_le bp with bz|bp
  · subst b
    by_contra no
    have pos:0<z.re^2+z.im^2:=by nlinarith
    let c:=-(a+1)/(2*(z.re^2+z.im^2))
    have ev:=H (c*z.re) (c*z.im)
    dsimp only [F] at ev;rw [mul_zero,add_zero] at ev
    have id:2*(c*z.re*z.re+c*z.im*z.im)= -(a+1):=by dsimp [c];field_simp;ring
    rw [id] at ev;linarith
  · have ev:=H (-z.re/b) (-z.im/b)
    dsimp only [F] at ev
    field_simp at ev;nlinarith
end EAC.ResultI.Weighted15
end
