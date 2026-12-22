module
public import WeightedCenteredCollar16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex
open scoped Classical
namespace EAC.ResultI.Weighted15.Divisor16
/-- Selecting a transverse projection never assumes a coordinate-axis slice is
nonidentical; the line is chosen from the original nonzero holomorphic germ. -/
theorem transverse_line {E:Type*}[NormedAddCommGroup E][NormedSpace ℂ E]
    {F:E→ℂ}{p:E}(af:AnalyticAt ℂ F p)(zero:F p=0)(non:¬ F =ᶠ[𝓝 p] 0):
    ∃v:E,v≠0 ∧ ¬(fun z:ℂ=>F (p+z•v))=ᶠ[𝓝 0] 0:=by
  by_contra! bad;apply non
  obtain ⟨r,rp,incl⟩:=Metric.mem_nhds_iff.mp af.eventually_analyticAt
  filter_upwards [Metric.ball_mem_nhds p (show 0<r/3 by positivity)] with q hq
  by_cases e:q=p
  · subst q;exact zero
  let v:=q-p;have vn:v≠0:=sub_ne_zero.mpr e
  have small:‖v‖<r/3:=by simpa only [Metric.mem_ball,dist_eq_norm] using hq
  let f:=fun z:ℂ=>F (p+z•v)
  have an:AnalyticOnNhd ℂ f (ball 0 2):=by
    intro z hz
    have zs:‖z‖<2:=by simpa [Metric.mem_ball] using hz
    have less:‖z‖*‖v‖<r:=by nlinarith [mul_le_mul_of_nonneg_right zs.le (norm_nonneg v)]
    apply (incl (a:=p+z•v) ?_).comp (f:=fun z:ℂ=>p+z•v) (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
    simpa [Metric.mem_ball,dist_eq_norm,norm_smul] using less
  have van:=an.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball (0:ℂ) 2).isPreconnected (mem_ball_self (by norm_num : (0:ℝ)<2)) (bad v vn)
  have fin:=van (show (1:ℂ)∈ball 0 2 by simp [Metric.mem_ball])
  simpa [f,v] using fin
def mate (v:ℂ × ℂ):ℂ × ℂ:=if v.2=0 then (0,1) else (1,0)
def lineFrame (p v:ℂ × ℂ)(w:ℂ × ℂ):ℂ × ℂ:=p+w.1•mate v+w.2•v
theorem lineFrame_analytic (p v w:ℂ × ℂ):AnalyticAt ℂ (lineFrame p v) w:=
  (analyticAt_const.add (analyticAt_fst.smul analyticAt_const)).add (analyticAt_snd.smul analyticAt_const)
theorem lineFrame_bijective (p v:ℂ × ℂ)(ne:v≠0):Function.Bijective (lineFrame p v):=by
  rcases p with ⟨a,b⟩;rcases v with ⟨c,d⟩
  by_cases dz:d=0
  · subst d
    have cz:c≠0:=by intro e;subst c;exact ne rfl
    constructor
    · rintro ⟨x,y⟩ ⟨w,z⟩ eq
      simp [lineFrame,mate,Prod.ext_iff] at eq
      exact Prod.ext eq.2 (eq.1.resolve_right cz)
    · rintro ⟨x,y⟩;refine ⟨(y-b,(x-a)/c),?_⟩
      simp [lineFrame,mate,Prod.ext_iff,cz]
  · constructor
    · rintro ⟨x,y⟩ ⟨w,z⟩ eq
      simp [lineFrame,mate,dz,Prod.ext_iff] at eq
      have e:y=z:=eq.2;subst z;exact Prod.ext (by grind) rfl
    · rintro ⟨x,y⟩;refine ⟨(x-a-(y-b)/d*c,(y-b)/d),?_⟩
      simp [lineFrame,mate,dz,Prod.ext_iff];ring
end EAC.ResultI.Weighted15.Divisor16
end
