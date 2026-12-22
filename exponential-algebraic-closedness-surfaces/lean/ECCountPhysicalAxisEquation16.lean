module
public import ECCountExactExpRead16
public import ECCountAxisRead16
@[expose] public section
noncomputable section
open Set Algebra Filter Topology
open scoped Classical IntermediateField.algebraAdjoinAdjoin
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16 Return14 Normal14 StrictCone Freeze15
open EACJensen16.Raw16 EACJensen16.OldGrowth
variable {K:Type}[Field K][Algebra ℂ K]{n k:ℕ}{q:(Point n→ℂ)→ₐ[ℂ]K}{V:Set (Point n)}
theorem physical_axis_equation (w:WeightedContact V)(A:Rows k n)(f:LaurentOver (baseRing q (noneRows n)) k)
    (t:ℂ)(nt:t≠0)(v:Vec 2)(h:Fin 2)
    (area:∀ᶠy in 𝓝 v,restored w t y∈addClosure V ∧∀i,lin (rowRead w i) (w.s (t,y))=y i)
    (an:AnalyticAt ℂ (restored w t) v)
    (D:∀i,ImplicitSlot (planeLinear w (addClosure V)) (slowInputs V A f i))
    (live:∀i,viewPoly _ ((D i).coeff 0) (restored w t v)≠0):
    let φ:=atPoint _ (restored w t v) area.self_of_nhds.1
    let inp:=slowInputs V A f
    HasDerivAt (fun s=>fixedMark w A (rawSlow A f) t (probeLine v h s))
      (graphSlope (fun i=>φ (inp (.inl i))) Subtype.val (fun j=>Complex.exp (φ (inp (.inr j))))
        (fun i=>(D (.inl i)).slope φ) (fun j=>(D (.inr j)).slope φ) h / t^(axisPower w h)) 0:=by
  intro φ inp
  let x(s:ℂ):=restored w t (probeLine v h s)
  let c(i)(s:ℂ):=viewPoly _ (inp i) (x s)
  have dj(i):HasDerivAt (c i) ((D i).slope φ h/t^(axisPower w h)) 0:=along_axis w nt v h area an _ (D i) (live i)
  have rd(i):c i 0=φ (inp i):=by dsimp only [c,x];rw [probeLine_zero];exact view_at _ _ _
  let p:=t^(axisPower w h)
  let ν:slowIndex A f→Row k:=Subtype.val
  have hv:=exp_read_deriv ν (fun i=>c (.inl i)) (fun j=>c (.inr j))
    (fun i=>(D (.inl i)).slope φ h/p) (fun j=>(D (.inr j)).slope φ h/p) 0 (fun i=>dj (.inl i)) (fun j=>dj (.inr j))
  simp only [rd] at hv
  have ev: (fun s=>fixedMark w A (rawSlow A f) t (probeLine v h s))=ᶠ[𝓝 0]
      (fun s=>expRead ν (fun i=>c (.inl i) s) (fun j=>c (.inr j) s)):=by
    have el:Tendsto (probeLine v h) (𝓝 0) (𝓝 v):=by simpa only [probeLine_zero] using (probeLine_hd v h).continuousAt.tendsto
    filter_upwards [el.eventually area] with s hs
    change ambientRead A (rawSlow A f) t (x s)=_
    rw [rawSlow_read];exact slow_view_read A f _ hs.1
  apply (hv.congr_of_eventuallyEq ev).congr_deriv
  simp only [graphSlope,ν,p,div_eq_mul_inv,add_mul,Finset.sum_mul,mul_assoc]
end EAC.ResultI.Weighted15.Block16
end
