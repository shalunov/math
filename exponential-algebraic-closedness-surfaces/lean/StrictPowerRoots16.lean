module
public import StrictRootCover16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Polynomial
open scoped Classical
namespace EAC.ResultI.Toric16.Kummer
open Normal14 StrictCone
variable {d:ℕ}

def powers (m:ℕ) (z:Vec d):Vec d:=fun i=>z i^m
theorem powers_an (m:ℕ) (z:Vec d):AnalyticAt ℂ (powers m) z:=
  analyticAt_pi_iff.mpr fun i=>(analyticAt_pi_iff.mp (show AnalyticAt ℂ (id : Vec d→Vec d) z from analyticAt_id) i).pow _
theorem powers_punctured {m:ℕ} (hm:0<m) {z:Vec d} (hz:z∈punctured d):powers m z∈punctured d:=
  fun i=>⟨mem_ball_zero_iff.mpr (by
    change ‖z i^m‖<1;rw [norm_pow];exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp (hz i).1) hm.ne'),
    pow_ne_zero _ (hz i).2⟩

/-- One power gives globally single-valued, jointly holomorphic, uniformly
bounded actual roots through *every* prescribed root point of the monic
equation. No topological-covering or existence-of-branches premise. -/
theorem bounded_sheets_local (P:Eqn d) (mon:P.Monic) (b:Vec d→Vec d) (ct:Continuous b) (ab:AnalyticOnNhd ℂ b (punctured d))
    (reg:∀x∈punctured d,∀y,(spec P (b x)).eval y=0→(spec P (b x)).derivative.eval y≠0) :
    ∃m:ℕ,0<m ∧ ∃M:ℝ,∀x∈punctured d,∀y,(spec P (b (powers m x))).eval y=0 →
      ∃f:Vec d→ℂ,f x=y ∧ AnalyticOnNhd ℂ f (punctured d) ∧
        ∀z∈punctured d,(spec P (b (powers m z))).eval (f z)=0 ∧ ‖f z‖≤M := by
  classical
  let v:LogDomain d:=fun _=>⟨(Branch.H_nonempty zero_lt_one).choose,(Branch.H_nonempty zero_lt_one).choose_spec⟩
  obtain ⟨m,hm,split⟩:=split_cover (@rho _ P b) (root_cover_local P mon b ct ab reg) v (rho_finite P mon b _)
  obtain ⟨M,bound⟩:=(compact_tube P mon b ct).exists_bound_of_continuousOn
    (continuous_snd (X:=Vec d) (Y:=ℂ)).continuousOn
  refine ⟨m,hm,M,?_⟩;intro x hx y hy
  let p:tube P b:=⟨(powers m x,y),ball_subset_closedBall (punctured_ball (powers_punctured hm hx)),hy⟩
  obtain ⟨F,fx,over⟩:=split ⟨x,hx⟩ p rfl
  let f (v:Vec d):=if h:v∈punctured d then (F ⟨v,h⟩).val.2 else 0
  have agree (z:↥(punctured d)):f z.val=(F z).val.2:=dif_pos z.property
  have c:ContinuousOn f (punctured d):=by
    apply continuousOn_iff_continuous_domRestrict.mpr
    rw [show (punctured d).domRestrict f=fun z=>(F z).val.2 from funext agree]
    exact continuous_snd.comp (continuous_subtype_val.comp F.continuous)
  have sol (z:Vec d) (hz:z∈punctured d): (spec P (b (powers m z))).eval (f z)=0 ∧ ‖f z‖≤M:=by
    let a:↥(punctured d):=⟨z,hz⟩
    rw [agree a]
    refine ⟨?_,bound _ (F a).2⟩
    change height P (b (powers m z),(F a).val.2)=0
    have he:(F a).val.1=powers m z:=over a
    rw [←he];exact (F a).2.2
  refine ⟨f,(agree ⟨x,hx⟩).trans (congrArg (fun u:tube P b=>u.val.2) fx),?_,sol⟩
  intro z hz
  let b' (u:Vec d):=b (powers m u)
  have ab':AnalyticAt ℂ b' z:=(ab _ (powers_punctured hm hz)).comp (powers_an m z)
  let V (q:Vec d × ℂ):=height P (b' q.1,q.2)
  have pair:AnalyticAt ℂ (fun q:Vec d × ℂ=>(b' q.1,q.2)) (z,f z):=
    (AnalyticAt.comp (f:=Prod.fst) (g:=b') ab' analyticAt_fst).prod analyticAt_snd
  have aV:AnalyticAt ℂ V (z,f z):=AnalyticAt.comp (f:=fun q:Vec d × ℂ=>(b' q.1,q.2)) (g:=height P) (analytic_height P _) pair
  obtain ⟨g,ag,_,_,uniq⟩:=analytic_simple_branch aV (sol z hz).1 ((spec P (b' z)).hasDerivAt _) (reg _ (powers_punctured hm hz) _ (sol z hz).1)
  have near:punctured d∈𝓝 z:=(punctured_open d).mem_nhds hz
  have ct:Tendsto (fun u=>(u,f u)) (𝓝 z) (𝓝 (z,f z)):=tendsto_id.prodMk_nhds (c.continuousAt near)
  apply ag.congr
  filter_upwards [ct.eventually uniq,near] with u hu inside
  exact hu (sol _ inside).1

theorem bounded_sheets (P:Eqn d) (mon:P.Monic) (b:Vec d→Vec d) (ab:∀x,AnalyticAt ℂ b x)
    (reg:∀x∈punctured d,∀y,(spec P (b x)).eval y=0→(spec P (b x)).derivative.eval y≠0) :
    ∃m:ℕ,0<m ∧ ∃M:ℝ,∀x∈punctured d,∀y,(spec P (b (powers m x))).eval y=0 →
      ∃f:Vec d→ℂ,f x=y ∧ AnalyticOnNhd ℂ f (punctured d) ∧
        ∀z∈punctured d,(spec P (b (powers m z))).eval (f z)=0 ∧ ‖f z‖≤M :=
  bounded_sheets_local P mon b (continuous_iff_continuousAt.mpr fun z=>(ab z).continuousAt) (fun z _=>ab z) reg

end EAC.ResultI.Toric16.Kummer
end
