module
public import WeightedNormalizedTest16
public import WeightedIsolatedOrders16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Classical
namespace EAC.ResultI.Weighted15.Divisor16
open EACJensen16 EAC EAC.ResultI EAC.ResultI.Count EAC.ResultI.Count.HP EAC.ResultI.Count.HP.Local
abbrev Plane:=ℂ × ℂ
abbrev ClockPlane:=ℂ × Plane
abbrev Coder (n:ℕ):=ClockPlane ≃ₜ Space n
theorem isolated_raw {p n:ℕ}{R:Space p→Space n→Prop}(decode:Coder n)(q:ℂ→Space p)
    {t:ℂ}{x:Plane}{F G:Plane→ℂ}
    (raw:∀ᶠv in 𝓝 (t,x),∀s:ℂ,R (q s) (decode v) ↔ v.1=t ∧ F v.2=0 ∧ G v.2=s)
    (zero:F x=0)(isol:∀ᶠv in 𝓝 x,F v=0→G v=G x→v=x):
    isoF R (q (G x)) (decode (t,x)):=by
  have near:∀ᶠv in 𝓝 (decode (t,x)),R (q (G x)) v→v=decode (t,x):=by
    have cv:Tendsto decode.symm (𝓝 (decode (t,x))) (𝓝 (t,x)):=by simpa using (decode.symm.continuous.continuousAt (x:=decode (t,x))).tendsto
    filter_upwards [cv.eventually raw,(continuous_snd.continuousAt.tendsto.comp cv).eventually isol] with y rr isoy
    intro yR
    obtain ⟨i,j,k⟩:=(rr _).mp (by simpa using yR)
    have eq:decode.symm y=(t,x):=Prod.ext i (isoy j k)
    exact decode.symm_apply_eq.mp eq
  obtain ⟨r,rp,sm⟩:=Metric.mem_nhds_iff.mp near
  exact ⟨(raw.self_of_nhds _).mpr ⟨rfl,zero,rfl⟩,r,rp,fun v close=>sm ((box_iff rp).mp close)⟩
def clockChart {F:Plane→ℂ}(A:DiscAtlas F 0 0)(e:Plane ≃ₜ Plane)(i:Fin A.size)(u:ℂ):Plane:=e (A.φ i u)
theorem clockChart_zero {F:Plane→ℂ}(A:DiscAtlas F 0 0)(e:Plane ≃ₜ Plane)(i:Fin A.size):
    clockChart A e i 0=e (0,0):=by simp [clockChart,DiscAtlas.φ,parametrization,A.center,zero_pow (A.epos i).ne']
theorem clockChart_cont {F:Plane→ℂ}(A:DiscAtlas F 0 0)(e:Plane ≃ₜ Plane)(i:Fin A.size):
    ContinuousAt (clockChart A e i) 0:=e.continuous.continuousAt.comp (A.analytic_φ i 0 (mem_ball_self (Real.exp_pos _))).continuousAt
theorem raw_discs {p n:ℕ}{R:Space p→Space n→Prop}(decode:Coder n)(q:ℂ→Space p)
    {t:ℂ}{F G:Plane→ℂ}(e:Plane ≃ₜ Plane)(A:DiscAtlas (F ∘ e) 0 0)(i:Fin A.size)
    (hol:AnalyticAt ℂ (G ∘ e) (0,0))
    (raw:∀ᶠv in 𝓝 (t,e (0,0)),∀s:ℂ,R (q s) (decode v) ↔ v.1=t ∧ F v.2=0 ∧ G v.2=s):
    ∀ᶠu in 𝓝 (0:ℂ),u≠0→deriv (G ∘ clockChart A e i) u≠0→
      isoF R (q (G (clockChart A e i u))) (decode (t,clockChart A e i u)):=by
  have cc:ContinuousAt (fun u=>(t,clockChart A e i u)) 0:=continuousAt_const.prodMk (clockChart_cont A e i)
  have ct:Tendsto (fun u=>(t,clockChart A e i u)) (𝓝 0) (𝓝 (t,e (0,0))):=by simpa only [clockChart_zero] using cc.tendsto
  have r2:=ct.eventually (eventually_eventually_nhds.mpr raw)
  filter_upwards [r2,A.perturbed_isolated i (G ∘ e) hol,isOpen_ball.mem_nhds (mem_ball_self (Real.exp_pos (A.h/A.e i)))] with u rr isou inside
  intro un nd
  apply isolated_raw decode q rr
  · exact (A.actual i u inside).2
  · have ev:=isou un nd
    have fc:Tendsto e.symm (𝓝 (clockChart A e i u)) (𝓝 (A.φ i u)):=by simpa [clockChart] using (e.symm.continuous.continuousAt (x:=clockChart A e i u)).tendsto
    filter_upwards [fc.eventually ev] with v hv
    intro fv gv
    exact e.symm_apply_eq.mp (hv (by simpa using fv) (by simpa [clockChart] using gv))
end EAC.ResultI.Weighted15.Divisor16
end
