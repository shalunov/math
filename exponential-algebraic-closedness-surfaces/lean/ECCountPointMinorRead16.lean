module
public import ECCountPhysicalAxisEquation16
public import StrictOriginalPointCharge16
@[expose] public section
noncomputable section
open Set Algebra Filter Topology
open scoped Classical IntermediateField.algebraAdjoinAdjoin
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16 Return14 Normal14 StrictCone Freeze15
open EACJensen16.Raw16 EACJensen16.OldGrowth
variable {K:Type}[Field K][Algebra ℂ K]{n k:ℕ}{q:(Point n→ℂ)→ₐ[ℂ]K}{V:Set (Point n)}
theorem read_minor_at (hq:Generic V q)(hc:ClosedG V)(w:WeightedContact V)(A:Rows k n)(f:LaurentOver (baseRing q (noneRows n)) k)
    (t:ℂ)(nt:t≠0)(v:Vec 2)(h:Fin 2)
    (area:∀ᶠy in 𝓝 v,restored w t y∈addClosure V ∧∀i,lin (rowRead w i) (w.s (t,y))=y i)
    (an:AnalyticAt ℂ (restored w t) v)(dg:DifferentiableAt ℂ (fixedMark w A (rawSlow A f) t) v)
    (D:∀i,ImplicitSlot (planeLinear w (addClosure V)) (slowInputs V A f i))
    (φ:OldRing q A→ₐ[ℂ]ℂ)(fits:Fits A φ (restored w t v))
    (nz:φ (addToOld hq A (ImplicitSlot.denom D))≠0):
    φ (numeratorSlope (addToOld hq A) (slowInputs V A f) D (fun i:slowIndex A f=>oldMon q A i) Subtype.val h)=
      φ (addToOld hq A (ImplicitSlot.denom D))*t^(axisPower w h)*fderiv ℂ (fixedMark w A (rawSlow A f) t) v (axis2 h):=by
  let τ:=atPoint _ (restored w t v) area.self_of_nhds.1
  let g:=addToOld hq A
  have eq:φ.comp g=τ:=by
    ext1 a
    exact addToOld_at hq A φ _ _ (fun i=>fits (.inl (.inl i))) a
  have prod:τ (ImplicitSlot.denom D)≠0:=by change (φ.comp g) (ImplicitSlot.denom D)≠0 at nz;rwa [eq] at nz
  have live:∀i,τ ((D i).coeff 0)≠0:=by
    unfold ImplicitSlot.denom at prod;rw [map_prod,Finset.prod_ne_zero_iff] at prod;exact fun i=>prod i (Finset.mem_univ _)
  let inp:=slowInputs V A f
  let y(j):=Complex.exp (τ (inp (.inr j)))
  have yrd(j):φ (mulRead q A j)=y j:=by
    have e:=fits (.inl (.inr j));change φ (mulRead q A j)=chi (A j) (expo (restored w t v)) at e
    rw [e,chi_expo];change _=Complex.exp (atPoint _ _ _ (asRow V (A j)));rw [row_physical]
  have mrd(i:slowIndex A f):φ (oldMon q A i)=toricMon (i:Row k) y:=by
    rw [oldMon_at hq hc A _ φ (fun j=>by rw [yrd];exact Complex.exp_ne_zero _)];simp only [yrd]
  have val:=numerator_read g inp D (fun i:slowIndex A f=>oldMon q A i) Subtype.val φ (by rwa [eq]) y mrd h
  rw [eq] at val
  have de:=physical_axis_equation w A f t nt v h area an D (fun i=>by rw [view_at _ _ area.self_of_nhds.1];exact live i)
  have ray:=dg.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℂ) (probeLine_hd v h) (probeLine_zero v h).symm
  have rr:=de.unique ray
  have powne:t^(axisPower w h)≠0:=pow_ne_zero _ nt
  rw [val]
  change _=((φ.comp g) (ImplicitSlot.denom D))*_*_
  rw [eq]
  let J:=graphSlope (fun i=>τ (inp (.inl i))) Subtype.val y (fun i=>(D (.inl i)).slope τ) (fun j=>(D (.inr j)).slope τ) h
  change J/t^(axisPower w h)=_ at rr
  rw [←rr];change τ (ImplicitSlot.denom D)*J=τ (ImplicitSlot.denom D)*t^axisPower w h*(J/t^axisPower w h)
  field_simp
end EAC.ResultI.Weighted15.Block16
end
