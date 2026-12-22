module
public import StrictFirstPhysicalUpper16
public import WeightedAffineSlice16
@[expose] public section
noncomputable section
set_option maxHeartbeats 500000
open Set Filter Topology Algebra Polynomial Matrix Metric Real
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Phase15 Count.HP.Path.Relative Count.HP.Path.Relative.Slab Return14 Normal14 StrictCone StrictCone.Freeze15 Leaf16 Leaf16.First Wronskian16 Divisor16
variable {n k:ℕ}{V:Set (Point n)}
def slopeFrame (c:ℂ):AffineSlice.Frame:=
  { toFun:=fun x=>(x.1-c*x.2,x.2)
    invFun:=fun x=>(x.1+c*x.2,x.2)
    left_inv:=fun x=>by ext <;> dsimp <;>ring
    right_inv:=fun x=>by ext <;> dsimp <;>ring
    map_add':=fun x y=>by ext <;> dsimp <;> ring
    map_smul':=fun a x=>by ext <;> dsimp <;> ring
    continuous_toFun:=by fun_prop
    continuous_invFun:=by fun_prop }
theorem slope_eq (c u:ℂ):AffineSlice.equation (slopeFrame c) u=pencilEq c u:=rfl
theorem slope_graph (c u:ℂ):AffineSlice.graph (slopeFrame c) u=pencilLift c u:=rfl
theorem pencil_return (c u:ℂ)(x:Plane)(eh:pencilEq c u x=0):pencilLift c u x.2=x:=by
  apply Prod.ext;swap;· rfl
  change u-c*x.2=x.1;change x.1+c*x.2-u=0 at eh;linear_combination -eh
theorem pencil_isol (c u x s:ℂ)(g:Plane→ℂ)(hol:AnalyticAt ℂ g (pencilPoint c u x s))
    (finite:analyticOrderAt (g∘pencilPoint c u x) s≠⊤):
    ∀ᶠp in 𝓝 (pencilPoint c u x s),pencilEq c u p=0→g p=0→p=pencilPoint c u x s:=by
  have a:AnalyticAt ℂ (pencilPoint c u x) s:=by unfold pencilPoint pencilLift;fun_prop
  have iso:= (hol.comp a).eventually_eq_zero_or_eventually_ne_zero.resolve_left (fun h=>finite (analyticOrderAt_eq_top.mpr h))
  rw [eventually_nhdsWithin_iff] at iso
  have back:Continuous (fun p:Plane=>p.2-x):=continuous_snd.sub continuous_const
  have val:(pencilPoint c u x s).2-x=s:=by change x+s-x=s;abel
  have acc:=(back.continuousAt (x:=pencilPoint c u x s)).tendsto
  change Tendsto _ _ (𝓝 ((pencilPoint c u x s).2-x)) at acc
  rw [val] at acc
  filter_upwards [acc.eventually iso] with p np;intro eq zero
  have ret:pencilPoint c u x (p.2-x)=p:=by unfold pencilPoint;rw [show x+(p.2-x)=p.2 by abel];exact pencil_return c u p eq
  have hit:p.2-x=s:=by by_contra bad;apply np bad;change g (pencilPoint c u x (p.2-x))=0;rw [ret,zero]
  rw [←hit,ret]
theorem pencil_exp_short (a:ℕ)(ap:0<a)(c:ℂ)(δ:ℝ)(dp:0<δ):∀ᶠt:ℂ in 𝓝[≠]0,
    ∀u x s:ℂ,s∈closedBall (0:ℂ) (exp (-(δ*lineScale a t)))→
      dist (pencilLift c u x) (pencilPoint c u x s)≤exp (-(δ/2*lineScale a t)):=by
  let C:=1+‖c‖;have cp:0<C:=by dsimp [C];positivity
  have tail:=((time_separation ap 0).2.1.const_mul_atTop (half_pos dp)).eventually_ge_atTop (log C)
  filter_upwards [tail] with t high;intro u x s hs
  have b:‖s‖≤exp (-(δ*lineScale a t)):=by simpa using hs
  have bound:C≤exp (δ/2*lineScale a t):=by rw [←exp_log cp];exact exp_le_exp.mpr high
  apply (pencil_dist c u x s).trans ((mul_le_mul bound b (norm_nonneg _) (exp_pos _).le).trans ?_)
  rw [←exp_add];apply exp_le_exp.mpr;ring_nf;exact le_rfl
end EAC.ResultI.Weighted15.Block16
end


