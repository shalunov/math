module
public import ECCountDeficitBudget16
@[expose] public section
noncomputable section
set_option maxHeartbeats 900000
open Set Filter Metric Real Polynomial Topology
open scoped Classical NNReal
namespace EAC.ResultI.Weighted15.Leaf16.Spread.OldArc
open Count.HP.Path.Relative.Slab Clock Wronskian16 StrictCone EACJensen16
variable {R:Type}[CommRing R][IsDomain R][Algebra ℂ R]{b k:ℕ}{x y:Fin k→R}
theorem marked_deficit_zero {a h:ℕ}(ap:0<a)(ah:a<h)
    (B:DifferentialLeaf R)(z:Fin b→R)(W:R[X])(P:LaurentRing (T B.L) b)
    (jet:PriorJet x y B z P W):∃up lo:Finset R[X],0∉lo ∧∀ε>0,∃δ>0,∀C≥0,∀H₀≥0,∀ᶠX:ℝ in atTop,
    ∀(p:OldArc x y)(r:ℝ),exp (-(C*X^a))≤r→Mero.D (p.readM W)=1→
    (∀s∈closedBall (0:ℂ) (2*r),markGood up lo p s (C*X^a) ∧(∀i,‖p.η s (z i)‖≤H₀*X^h) ∧ (∀c:R,AnalyticAt ℂ (fun w=>p.η w c) s))→
    ∃α∈P.coeff.support,let H:=(p.η 0 (weightArg z α)).re
      (∀i∈P.coeff.support,(p.η 0 (weightArg z i)).re≤H) ∧
      (‖valF B z P p 0‖≤exp (H-ε*X^h)→∃s∈closedBall (0:ℂ) (exp (-(δ*X^h))),valF B z P p s=0 ∧ analyticOrderAt (valF B z P p) s≠⊤):=by
  classical
  obtain ⟨N,np,m,hi,lo,clean,core⟩:=prior_deficit_data B z W P jet
  refine ⟨hi,lo,clean,?_⟩;intro ε ep
  obtain ⟨δ,δp,produce⟩:=two_rate_zero ah N ε ep
  refine ⟨δ,δp,?_⟩;intro C cp H₀ hp
  have sp:0≤spanMax P:=by dsimp [spanMax];positivity
  obtain ⟨c₁,c₁p,sc⟩:=shrink_cost a h ap C (spanMax P*H₀) cp (mul_nonneg sp hp)
  obtain ⟨c₂,c₂p,jc⟩:=norm_jet_cost N m C cp
  let M:ℝ:=P.coeff.support.card*exp 1
  have mp:0≤M:=by dsimp [M];positivity
  let c:=max c₁ (max c₂ (M+2*C))
  have one:c₁≤c:=le_max_left .. 
  have two:c₂≤c:=(le_max_left ..).trans (le_max_right ..)
  have three:M+2*C≤c:=(le_max_right ..).trans (le_max_right ..)
  filter_upwards [produce c,eventually_ge_atTop (1:ℝ)] with X step xp
  have al:1≤X^a:=one_le_pow₀ xp
  have ax:0≤X^a:=zero_le_one.trans al
  intro p r rad vel held
  have rp:=lt_of_lt_of_le (exp_pos _) rad
  obtain ⟨i,ii,cap,an,⟨j,der⟩,ub⟩:=core p vel r (H₀*X^h) (C*X^a) rp (by positivity) (by positivity) held
  refine ⟨i,ii,?_⟩;intro H;refine ⟨cap,?_⟩;intro low
  let f:=fun s=>(exp (-H):ℂ)*valF B z P p s
  let ρ:=r/(2*(spanMax P*(H₀*X^h)+1))
  have pp:0<2*(spanMax P*(H₀*X^h)+1):=by positivity
  have ρp:0<ρ:=div_pos rp pp
  let d:ℝ≥0:=⟨ρ,ρp.le⟩
  have rs:ρ≤2*r:=by dsimp [ρ];rw [div_le_iff₀ pp];nlinarith [mul_nonneg rp.le (mul_nonneg sp (mul_nonneg hp (by positivity : 0≤X^h)))]
  have rad':exp (-(c*X^a))≤(d:ℝ):=calc
    _≤exp (-(c₁*X^a)):=by gcongr
    _≤ρ:=by simpa only [ρ,mul_assoc] using sc X xp r rad
  have small:‖f 0‖≤exp (-(ε*X^h)):=by
    change ‖(exp (-H):ℂ)*_‖≤_
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    calc _≤exp (-H)*exp (H-ε*X^h):=by gcongr
         _=_:=by rw [←exp_add];congr 1;ring
  have bounded(s)(hs:s∈sphere (0:ℂ) d):‖f s‖≤exp (c*X^a):=calc
    _≤P.coeff.support.card*(exp (C*X^a))^2*exp 1:=ub s (sphere_subset_closedBall hs)
    _=M*exp ((2*C)*X^a):=by dsimp [M];rw [←exp_nat_mul];push_cast;rw [mul_assoc (2:ℝ)];ring
    _≤exp (M*X^a)*exp ((2*C)*X^a):=by gcongr;exact constant_cost _ _ mp al
    _≤_:=by rw [←exp_add,←add_mul];gcongr
  have dj:exp (-(c*X^a))≤‖iteratedDeriv j.val f 0/(j.val.factorial:ℂ)‖:=
    (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right two ax))).trans (jc _ al f j der)
  obtain ⟨s,hs,zr,nf⟩:=step f d rad' (an.mono (closedBall_subset_closedBall rs)) small bounded ⟨⟨j.val,by omega⟩,dj⟩
  have nz:(exp (-H):ℂ)≠0:=by exact_mod_cast (exp_pos _).ne'
  refine ⟨s,hs,(mul_eq_zero.mp zr).resolve_left nz,?_⟩
  intro dead;apply nf
  have gh:=analyticOrderAt_eq_top.mp dead
  apply analyticOrderAt_eq_top.mpr
  exact gh.mono fun a ha=>by dsimp [f];rw [ha,mul_zero]
end EAC.ResultI.Weighted15.Leaf16.Spread.OldArc
end
