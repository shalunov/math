module
public import StrictImmersedGerm16
public import StrictCommonTrace15
@[expose] public section
noncomputable section
open Set Filter Topology Module Matrix
open scoped Classical
namespace EAC.ResultI.Toric16.General16
open StrictCone StrictCone.Star16 StrictCone.Atlas15 Residue
variable {n d k:ℕ} {W:Set (Point n)}

theorem form_injective (P:Matrix (Fin d) (Fin n) ℂ) (g:Vec d→Vec n) (z:Vec d) (an:AnalyticAt ℂ g z)
    (non:invariantForm P (fun i t=>g t i) z axis≠0):Function.Injective (fderiv ℂ g z):=by
  let h(i:Fin n):Vec n→ℂ:=fun t=>t i
  have eq:=invariantForm_pullback P h g z axis (fun i=>(ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _:Fin n=>ℂ) i).differentiableAt) an.differentiableAt
  let B:=Pi.basisFun ℂ (Fin d)
  have ea:(B:Fin d→Vec d)=axis:=by ext i l;simp [B,axis,Pi.basisFun_apply]
  apply (LinearMap.injective_of_linearIndependent (f:=(fderiv ℂ g z).toLinearMap) (v:=axis) (by rw [←ea];exact B.span_eq))
  by_contra dep
  apply non
  exact eq.trans ((invariantForm P h (g z)).toAlternatingMap.map_linearDependent _ dep)

def centerAt (j:Fin (d+1)) (y:Vec d) (s:Vec (d+1)) := faceLift j y+permCoords (orient j).symm s
@[simp] theorem center_zero(j:Fin (d+1))(y:Vec d):centerAt j y 0=faceLift j y:=by simp [centerAt]
@[simp] theorem center_norm(j:Fin (d+1))(y:Vec d)(s:Vec (d+1)):centerAt j y s j=s 0:=by
  change faceLift j y j+s ((orient j).symm j)=s 0;simp [orient]
@[simp] theorem center_plane(j:Fin (d+1))(y z:Vec d):centerAt j y (plane z)=faceLift j (y+z):=by
  have eq:plane z=boundaryInclusion d z:=by ext i;cases i using Fin.cases <;> rfl
  rw [map_add,eq];rfl
theorem center_an(j:Fin (d+1))(y:Vec d):AnalyticAt ℂ (centerAt j y) 0:=
  analyticAt_const.add ((permCoords (orient j).symm).analyticAt _)
theorem tor_of_face {j:Fin (d+1)} {z:Vec (d+1)} (r:Torus (facePoint j z)) (p:z j≠0):Torus z:=by
  intro i; obtain ⟨b,rfl⟩:=(orient j).surjective i
  cases b using Fin.cases with
  | zero=>simpa [orient] using p
  | succ b=>exact r b

/-- Move a generic face point to zero while retaining only its actual
normal power. The other factors are true units. The face form is carried
exactly through translation, and the chart still maps to the original W. -/
theorem center_face (C:Rows n (d+1)) (u:Fin n→Vec (d+1)→ℂ) (j:Fin (d+1))
    (au:∀i,AnalyticAt ℂ (u i) 0) (nu:∀i,u i 0≠0)
    (inc:∀ᶠ t in 𝓝 0,Torus t→∃p∈W,p.2=fun i=>chartMonomial C u i t)
    (Q:Matrix (Fin d) (Fin n) ℂ)
    (face:∃ᶠ y in 𝓝 (0:Vec d),Torus y ∧ ∀ᶠ t in 𝓝 y,invariantForm Q (chartMonomial (faceOrders C j) (faceUnits u j)) t axis≠0):
    ∃U:Vec (d+1)→Vec n,AnalyticAt ℂ U 0 ∧ Torus (U 0) ∧
      (∀ᶠ t in 𝓝 0,Torus t→∃p∈W,p.2=rescale (fun i=>C i j) (t 0) (U t)) ∧
      invariantForm Q (fun i z=>U (plane z) i) 0 axis≠0:=by
  let F:=faceLift j
  have tend:Tendsto F (𝓝 0) (𝓝 0):=by simpa [F] using (faceLift j).continuous.continuousAt (x:=0) |>.tendsto
  have within:=inc.eventually_nhds
  have marks:=eventually_all.mpr (fun i=>(au i).eventually_analyticAt.and ((au i).continuousAt.eventually_ne (nu i)))
  obtain ⟨y,⟨ty,vol⟩,near,live⟩:=(face.and_eventually (tend.eventually (within.and marks))).exists
  let e:=centerAt j y
  let U(s:Vec (d+1))(i:Fin n):=stripAt C u j i (e s)
  have an (i):AnalyticAt ℂ (stripAt C u j i) (F y):=by
    apply (live i).1.mul
    exact (analytic_monMap_at _ i (facePoint j (F y)) (by simpa [F] using ty)).comp ((faceProj j).analyticAt _)
  have ue:e 0=F y:=center_zero ..
  have Uan:AnalyticAt ℂ U 0:=by
    apply analyticAt_pi_iff.mpr;intro i
    change AnalyticAt ℂ (stripAt C u j i ∘ e) 0
    exact AnalyticAt.comp (f:=e) (g:=stripAt C u j i) (by rw [ue];exact an i) (center_an j y)
  have nU(i):U 0 i≠0:=by
    change u i (e 0)*monMap _ (facePoint j (e 0)) i≠0
    rw [ue,show facePoint j (F y)=y from proj_faceLift ..];exact mul_ne_zero (live i).2 (mon_torus _ ty i)
  have et:Tendsto e (𝓝 0) (𝓝 (F y)):=by simpa only [e,F,center_zero] using (center_an j y).continuousAt.tendsto
  have ct:Tendsto (fun t=>facePoint j (e t)) (𝓝 0) (𝓝 y):=by
    have copy:faceProj j (F y)=y:=proj_faceLift ..
    simpa only [copy,faceProj_apply,Function.comp_def] using (faceProj j).continuous.continuousAt.tendsto.comp et
  have tor:∀ᶠt in 𝓝 0,Torus (facePoint j (e t)):=ct.eventually ((torus_isOpen _).mem_nhds ty)
  refine ⟨U,Uan,nU,?_,?_⟩
  · filter_upwards [et.eventually near,tor] with t hit good tt
    obtain ⟨p,hp,eq⟩:=hit (tor_of_face good (by change centerAt _ _ _ _≠0;rw [center_norm];exact tt 0))
    refine ⟨p,hp,eq.trans (funext (fun i=>?_))⟩
    rw [factor_at,show e t j=t 0 from center_norm ..];rfl
  let h:=chartMonomial (faceOrders C j) (faceUnits u j)
  let tr:Vec d→Vec d:=fun z=>y+z
  have htr:HasFDerivAt tr (ContinuousLinearMap.id ℂ _) 0:=by simpa [tr] using (hasFDerivAt_id (𝕜:=ℂ) (0:Vec d)).const_add y
  have strip(i): (fun z=>U (plane z) i)=h i∘tr:=by
    ext z;change stripAt C u j i (centerAt j y (plane z))=_;rw [center_plane,stripAt_face];rfl
  rw [show (fun i z=>U (plane z) i)=(fun i=>h i∘tr) from funext strip]
  have eq:=invariantForm_pullback Q h tr 0 axis (fun i=>by
    rw [show tr 0=y from add_zero _];apply (chartMonomial_analytic _ _ _ ty _ i).differentiableAt
    intro l; exact AnalyticAt.comp (f:=faceLift j) (live l).1 ((faceLift j).analyticAt _)) htr.differentiableAt
  rw [eq,htr.fderiv,show tr 0=y from add_zero _];exact vol.self_of_nhds
end EAC.ResultI.Toric16.General16
end
