module
public import WeightedSmoothOrder16
public import StrictAnalyticImplicit14
@[expose] public section
noncomputable section
open Filter MeromorphicAt MeasureTheory MeromorphicOn Metric Real Set Topology
open scoped Classical
namespace EACJensen16
variable {c:ℂ} {f:ℂ→ℂ} {r R:ℝ}

open EAC EAC.ResultI EAC.ResultI.Count.HP EAC.ResultI.Phase15 EAC.ResultI.StrictCone
namespace Raw16
variable {d:ℕ}
def freeLine (x:Vec (d+1))(s:ℂ):Vec (d+1):=Fin.cons s (Fin.tail x)
theorem free_center (x:Vec (d+1)):freeLine x (x 0)=x:=Fin.cons_self_tail x
theorem line_analytic (x:Vec (d+1))(s:ℂ):AnalyticAt ℂ (freeLine x) s:=by
  apply analyticAt_pi_iff.mpr;intro j;cases j using Fin.cases with
  | zero=>simpa [freeLine,Function.id_def] using (analyticAt_id (𝕜:=ℂ) (z:=s))
  | succ j=>exact analyticAt_const
def slice (T:Vec (d+1)→Vec (d+1))(x y:Vec (d+1)):Prop:=Fin.tail (T y)=Fin.tail (T x)
theorem implicit_chart (T:Vec (d+1)→Vec (d+1))(x:Vec (d+1))(ix:Fin (d+1))
    (an:AnalyticAt ℂ T x)(rank:Function.Injective (fderiv ℂ T x))(free:∀y,T y 0=y ix):
    ∃h:ℂ→Vec (d+1),AnalyticAt ℂ h (x ix) ∧ h (x ix)=x ∧
      (∀ᶠs in 𝓝 (x ix),h s ix=s ∧ slice T x (h s)) ∧
      ∀ᶠy in 𝓝 x,slice T x y ↔ y=h (y ix):=by
  obtain ⟨g,ag,l,r⟩:=analytic_inverse_germ an rank
  let ℓ:=freeLine (T x)
  have eq:ℓ (x ix)=T x:=by rw [←free x];exact free_center _
  have al:AnalyticAt ℂ ℓ (x ix):=line_analytic _ _
  let h:=g ∘ ℓ
  have ah:AnalyticAt ℂ h (x ix):=ag.comp_of_eq al eq
  have center:h (x ix)=x:=by change g (ℓ _)=_;rw [eq,l.self_of_nhds]
  have rr:∀ᶠs in 𝓝 (x ix), T (h s)=ℓ s:=(eq ▸ al.continuousAt.tendsto).eventually r
  have values:∀ᶠs in 𝓝 (x ix),h s ix=s ∧ slice T x (h s):=by
    filter_upwards [rr] with s hs
    constructor
    · rw [←free (h s),hs];exact Fin.cons_zero ..
    · change Fin.tail (T (h s))=_;rw [hs];exact Fin.tail_cons ..
  refine ⟨h,ah,center,values,?_⟩
  filter_upwards [l,(continuous_apply ix).continuousAt.eventually values] with y hy hv
  constructor
  · intro sl
    have ty:T y=ℓ (y ix):=by
      funext j;cases j using Fin.cases with
      | zero=>exact free y
      | succ j=>exact congrFun sl j
    exact hy.symm.trans (congrArg g ty)
  · rintro ey;exact ey ▸ hv.2
end Raw16
end EACJensen16
end
