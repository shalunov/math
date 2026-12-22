module
public import StrictFirstCanonicalSlice16
public import WeightedFiniteChargeCosts16
@[expose] public section
noncomputable section
open Set Filter Topology Algebra Polynomial Real Metric
open scoped Classical
namespace EAC.ResultI.Weighted15.Leaf16.First
open Return14 StrictCone Spread Wronskian16 Count.HP.Path.Relative.Slab
variable {n k:ℕ}{V:Set (Point n)}(w:WeightedContact V)[(coordIdeal (addClosure V)).IsPrime](c:ℂ)(B:Rows k n)
def GoodTerm (z:Vec 3)(P:LaurentRing (Jfield V) k)(s:ℂ)(H D:ℝ):Prop:=
  ∀r∈P.coeff.support,let v:=Qread w (P.coeff r);
    ‖atom w c z v.num s‖≤exp D ∧ exp (-D)≤‖atom w c z v.den s‖ ∧‖phase w c z B r s‖≤H*D
theorem good_upper (P:LaurentRing (Jfield V) k)(H:ℝ):
    ∀ᶠD:ℝ in atTop,∀z s,GoodTerm w c B z P s H D→‖physicalValue w c z B P s‖≤exp ((3+H)*D):=by
  filter_upwards [EACJensen16.eventual_absorb P.coeff.support.card (2+H) (3+H) (by linarith)] with D high z s h
  have each (r)(hr:r∈P.coeff.support):let v:=Qread w (P.coeff r);
      ‖atom w c z v.num s/atom w c z v.den s*Complex.exp (phase w c z B r s)‖≤exp ((2+H)*D):=by
    intro v;obtain ⟨num,den,arg⟩:=h r hr
    rw [norm_mul,norm_div,Complex.norm_exp,show (2+H)*D=D+D+H*D by ring,exp_add,exp_add]
    apply mul_le_mul _ (exp_le_exp.mpr ((Complex.re_le_norm _).trans arg)) (exp_pos _).le (by positivity)
    apply (div_le_iff₀ ((exp_pos _).trans_le den)).mpr
    calc _≤exp D:=num
         _=exp D*exp D*exp (-D):=by rw [mul_assoc,←exp_add,add_neg_cancel,exp_zero,mul_one]
         _≤_:=by gcongr
  apply (norm_sum_le ..).trans
  exact (Finset.sum_le_sum each).trans (by simpa using high.le)
theorem good_analytic (z:Vec 3)(P:LaurentRing (Jfield V) k)(s:ℂ)(H D:ℝ)
    (a:∀h:Ring w,AnalyticAt ℂ (atom w c z h) s)(f:∀r,AnalyticAt ℂ (phase w c z B r) s)
    (h:GoodTerm w c B z P s H D):AnalyticAt ℂ (physicalValue w c z B P) s:=by
  apply Finset.analyticAt_fun_sum;intro r hr
  exact ((a _).div (a _) (norm_ne_zero_iff.mp ((exp_pos _).trans_le (h r hr).2.1).ne')).mul (f _).cexp
end EAC.ResultI.Weighted15.Leaf16.First
end

