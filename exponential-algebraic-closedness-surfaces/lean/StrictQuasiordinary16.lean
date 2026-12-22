module
public import StrictBranchProduct16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Polynomial
open scoped Classical
namespace EAC.ResultI.Toric16.Kummer
open Normal14 StrictCone Newton EAC.ResultI.Toric16.Cauchy
variable {d:ℕ}

/-- Abhyankar–Jung type splitting on a pre-existing discriminant chart.
A single ramified power makes EVERY root a holomorphic sheet, including all
ramified boundary and intersection fibres, with the correct multiplicities. -/
theorem quasiordinary_sheets (P:Eqn d) (mon:P.Monic) (b:Vec d→Vec d)
    (ct:Continuous b) (ab:AnalyticOnNhd ℂ b (ball 0 1))
    (reg:∀x∈punctured d,∀y,(spec P (b x)).eval y=0→(spec P (b x)).derivative.eval y≠0):
    ∃m:ℕ,0<m ∧ ∃g:Fin P.natDegree→Vec d→ℂ,(∀j,AnalyticOnNhd ℂ (g j) (ball 0 rad)) ∧
      ∀x∈ball (0:Vec d) rad,∀y:ℂ,height P (b (powers m x),y)=∏j,(y-g j x):=by
  classical
  obtain ⟨m,hm,M,bank⟩:=bounded_sheets_local P mon b ct (fun z hz=>ab z (punctured_ball hz)) reg
  let F (z:Vec d):=spec P (b (powers m z))
  have fm (z): (F z).Monic:=mon.map _
  have deg (z):(F z).natDegree=P.natDegree:=mon.natDegree_map _
  let p:Vec d:=fun _=>1/4
  have psmall:p∈ball 0 rad:=mem_ball_zero_iff.mpr ((pi_norm_lt_iff (by norm_num [rad])).mpr (fun i=>by norm_num [p,rad]))
  have pin:p∈punctured d:=fun i=>by constructor <;>norm_num [p,mem_ball_zero_iff]
  obtain ⟨s,inj,rt⟩:=all_roots_numbered (F p) (fm _) (reg _ (powers_punctured hm pin))
  let s' (i:Fin P.natDegree):=s (i.cast (deg p).symm)
  have root (i): (F p).eval (s' i)=0:=rt _
  choose f hit hol sol using fun i=>bank p pin (s' i) (root i)
  choose g ag eg using fun i=>bounded_extends (f i) M (hol i) (fun z hz=>(sol i z hz).2)
  have small {x:Vec d} (hx:x∈ball 0 rad):∀j,‖x j‖<rad:=(pi_norm_lt_iff (by norm_num [rad])).mp (mem_ball_zero_iff.mp hx)
  have ao (j):AnalyticOnNhd ℂ (g j) (ball 0 rad):=fun x hx=>ag j x (small hx)
  have atp (i):g i p=s' i:=(eg i p pin (small psmall)).trans (hit i)
  have gip:Function.Injective (fun i=>g i p):=by
    intro i j eq;change g i p=g j p at eq;rw [atp,atp] at eq;exact (Fin.cast_injective _) (inj eq)
  have dist (i j:Fin P.natDegree):∀ᶠ x in 𝓝 p,i≠j→g i x≠g j x:=by
    by_cases h:i=j
    · simp [h]
    have e:=((ao i p psmall).continuousAt.sub (ao j p psmall).continuousAt).eventually_ne (sub_ne_zero.mpr (gip.ne h))
    exact e.mono fun _ he _=>sub_ne_zero.mp he
  have around:∀ᶠ x in 𝓝 p,Function.Injective (fun j=>g j x):=by
    filter_upwards [eventually_all.mpr (fun i=>eventually_all.mpr (dist i))] with x e i j
    exact not_imp_not.mp (e i j)
  have roots:∀ᶠ x in 𝓝 p,∀j,(F x).eval (g j x)=0:=by
    filter_upwards [isOpen_ball.mem_nhds psmall,(punctured_open d).mem_nhds pin] with x sm hp j
    rw [eg j x hp (small sm)];exact (sol j x hp).1
  refine ⟨m,hm,g,ao,fun x hx y=>?_⟩
  let H (v:Vec d):=height P (b (powers m v),y)
  have an:AnalyticOnNhd ℂ H (ball 0 rad):=by
    intro v hv
    have p1:powers m v∈ball (0:Vec d) 1:=mem_ball_zero_iff.mpr ((pi_norm_lt_iff zero_lt_one).mpr (fun i=>by
      change ‖v i^m‖<1;rw [norm_pow];exact pow_lt_one₀ (norm_nonneg _) ((small hv i).trans (by norm_num [rad])) hm.ne'))
    exact (analytic_height P _).comp (((ab _ p1).comp (powers_an _ _)).prod analyticAt_const)
  apply an.eqOn_of_preconnected_of_eventuallyEq (g:=fun v=>∏j,(y-g j v))
    (fun v hv=>Finset.analyticAt_fun_prod _ fun j _=>analyticAt_const.sub (ao j v hv))
    (convex_ball _ _).isPreconnected psmall _ hx
  filter_upwards [roots,around] with z hz iz
  exact eval_numbered (F z) (fm z) _ iz (deg z) hz y

end EAC.ResultI.Toric16.Kummer
end
