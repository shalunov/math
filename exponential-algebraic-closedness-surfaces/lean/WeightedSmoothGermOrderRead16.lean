module
public import WeightedPhysicalOrders16
@[expose] public section
noncomputable section
open Filter MeromorphicAt MeasureTheory MeromorphicOn Metric Real Set Topology
open scoped Classical
namespace EACJensen16.Raw16
open EAC EAC.ResultI EAC.ResultI.Count EAC.ResultI.Count.HP EAC.ResultI.Phase15 EAC.ResultI.StrictCone EAC.ResultI.StrictCone.Freeze15
variable {d p n b:ℕ}
def ChartGerm (f:Vec (d+1)→Vec n)(H:Rows b n)(c a:Fin b→Fin p)(q:Vec p)
    (F:Fin d→MvPolynomial (Vars p (d+1) n b) ℂ)(x:Vec (d+1))(ix:Fin (d+1))(h:ℂ→Vec (d+1)):Prop:=
  AnalyticAt ℂ h (x ix) ∧h (x ix)=x ∧∀ᶠs in 𝓝 (x ix),h s ix=s ∧∀j,value f H c a q (h s) (F j)=0

theorem chart_unique {f:Vec (d+1)→Vec n}{H:Rows b n}{c a:Fin b→Fin p}{q:Vec p}
    {F:Fin d→MvPolynomial (Vars p (d+1) n b) ℂ}{G:MvPolynomial (Vars p (d+1) n b) ℂ}{x:Vec (d+1)}
    (T:SmoothSlice f H c a q F G x){l r:ℂ→Vec (d+1)}
    (hl:ChartGerm f H c a q F x T.ix l)(hr:ChartGerm f H c a q F x T.ix r):
    l=ᶠ[𝓝 (x T.ix)] r:=by
  let S:=testFrame (fun j z=>value f H c a q z (F j)) T.ix
  obtain ⟨h,_,_,_,eq⟩:=implicit_chart S x T.ix T.an T.rank (fun _=>Fin.cons_zero ..)
  have one(g:ℂ→Vec (d+1))(hg:ChartGerm f H c a q F x T.ix g):g=ᶠ[𝓝 (x T.ix)]h:=by
    have ne:Tendsto g (𝓝 (x T.ix)) (𝓝 x):=by simpa only [hg.2.1] using hg.1.continuousAt.tendsto
    filter_upwards [ne.eventually eq,hg.2.2] with s e hh
    have sl:slice S x (g s):=by
      funext j;change value _ _ _ _ _ _ (F j)=value _ _ _ _ _ _ (F j);rw [hh.2,T.roots]
    simpa only [hh.1] using (e.mp sl)
  exact (one _ hl).trans (one _ hr).symm
def rawOrder {f:Vec (d+1)→Vec n}{H:Rows b n}{c a:Fin b→Fin p}{q:Vec p}
    {F:Fin d→MvPolynomial (Vars p (d+1) n b) ℂ}{G:MvPolynomial (Vars p (d+1) n b) ℂ}{x:Vec (d+1)}
    (T:SmoothSlice f H c a q F G x)(m:ℕ):Prop:=
  ∃h:ℂ→Vec (d+1),ChartGerm f H c a q F x T.ix h ∧ analyticOrderAt (fun s=>value f H c a q (h s) G) (x T.ix)=(m:ℕ∞)
theorem order_on_every_chart {f:Vec (d+1)→Vec n}{H:Rows b n}{c a:Fin b→Fin p}{q:Vec p}
    {F:Fin d→MvPolynomial (Vars p (d+1) n b) ℂ}{G:MvPolynomial (Vars p (d+1) n b) ℂ}{x:Vec (d+1)}
    (T:SmoothSlice f H c a q F G x)(m:ℕ)(o:rawOrder T m){h:ℂ→Vec (d+1)}
    (e:ChartGerm f H c a q F x T.ix h):analyticOrderAt (fun s=>value f H c a q (h s) G) (x T.ix)=(m:ℕ∞):=by
  obtain ⟨g,gg,ord⟩:=o;rw [←ord];apply analyticOrderAt_congr
  exact (chart_unique T e gg).mono fun j eq=>congrArg (fun v=>value f H c a q v G) eq
end EACJensen16.Raw16
end
