module
public import ECCountPhysicalEtale16
public import StrictPlaneInverseMinor16
@[expose] public section
noncomputable section
open Set Filter Topology Algebra
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Normal14 Return14 Phase15 StrictCone Freeze15 EACJensen16.Raw16
variable {n:ℕ}{V:Set (Point n)}
def probeLine (v:Vec 2)(h:Fin 2)(s:ℂ):Vec 2:=v+s •axis2 h
theorem probeLine_hd (v:Vec 2)(h:Fin 2):HasDerivAt (probeLine v h) (axis2 h) 0:=by
  unfold probeLine
  simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℂ)).smul_const (axis2 h)).const_add v
@[simp] theorem probeLine_zero (v:Vec 2)(h:Fin 2):probeLine v h 0=v:=by simp [probeLine]
theorem along_axis (w:WeightedContact V){t:ℂ}(tn:t≠0)(v:Vec 2)(h:Fin 2)
    (area:∀ᶠy in 𝓝 v,restored w t y∈addClosure V ∧∀i,lin (rowRead w i) (w.s (t,y))=y i)
    (an:AnalyticAt ℂ (restored w t) v)
    (a:CoordRing (addClosure V))(D:ImplicitSlot (planeLinear w (addClosure V)) a)
    (live:viewPoly _ (D.coeff 0) (restored w t v)≠0):
    HasDerivAt (fun s=>viewPoly _ a (restored w t (probeLine v h s)))
      (D.slope (atPoint _ (restored w t v) area.self_of_nhds.1) h/t^(axisPower w h)) 0:=by
  let x(s:ℂ):=restored w t (probeLine v h s)
  have el:Tendsto (probeLine v h) (𝓝 0) (𝓝 v):=by simpa only [probeLine_zero] using (probeLine_hd v h).continuousAt.tendsto
  have ea:=el.eventually area
  have dom:∀ᶠs in 𝓝 (0:ℂ),x s∈addClosure V:=ea.mono (fun s hs=>hs.1)
  have x0:x 0=restored w t v:=by simp [x]
  have ana:AnalyticAt ℂ x 0:=by
    apply AnalyticAt.comp (g:=restored w t)
    · simpa only [probeLine_zero] using an
    · unfold probeLine;fun_prop
  let v'(j:Fin 2):ℂ:=axis2 h j/t^(axisPower w j)
  have dj(j:Fin 2):HasDerivAt (fun s:ℂ=>viewPoly (addClosure V) (planeLinear w (addClosure V) j) (x s)) (v' j) 0:=by
    have hd:HasDerivAt (fun s:ℂ=>(probeLine v h s) j / t^(axisPower w j)) (v' j) 0:=by
      have ax:=((hasDerivAt_id (0:ℂ)).mul_const (axis2 h j)).const_add (v j)
      simpa only [probeLine,Pi.add_apply,Pi.smul_apply,smul_eq_mul,id_eq,one_mul,v'] using ax.div_const (t^axisPower w j)
    apply hd.congr_of_eventuallyEq
    exact ea.mono fun s hs=>plane_read_exact w tn _ hs.1 hs.2 j
  have safe:viewPoly _ (D.coeff 0) (x 0)≠0:=by rwa [x0]
  have df:=curve_view_slope _ _ D x 0 dom ana v' dj safe
  have val: (∑j,D.slope (atPoint _ (x 0) dom.self_of_nhds) j*v' j)=
    D.slope (atPoint _ (restored w t v) area.self_of_nhds.1) h/t^(axisPower w h):=by
    simp [v',axis2,Pi.single_apply,ite_div,mul_ite,x0,div_eq_mul_inv]
  exact val ▸ df
end EAC.ResultI.Weighted15.Block16
end
