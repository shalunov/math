module
public import StrictFaceCenter16
@[expose] public section
noncomputable section
open Set Filter Topology Module Matrix
open scoped Classical
namespace EAC.ResultI.Toric16.General16
open StrictCone StrictCone.Star16 StrictCone.Atlas15 Residue
variable {n d:ℕ} {W:Set (Point n)}

def Planes (W:Set (Point n)) (d:ℕ):Prop:=∃S:Finset (Submodule ℝ (WeightCone n)),
  (∀L∈S,finrank ℝ L≤d) ∧ ∀x∈Trop W,∃L∈S,x∈L
def Live (W:Set (Point n)) (P:Matrix (Fin d) (Fin n) ℂ):Prop:=
  ∃g:Vec d→Vec n,AnalyticAt ℂ g 0 ∧ Torus (g 0) ∧
    (∀ᶠt in 𝓝 0,∃p∈W,p.2=g t) ∧ invariantForm P (fun i z=>g z i) 0 axis≠0
def OneFace (W:Set (Point n)) (P:Matrix (Fin (d+1)) (Fin n) ℂ):Prop:=
  ∃(C:Rows n (d+1)) (u:Fin n→Vec (d+1)→ℂ) (j:Fin (d+1)),(∀i,AnalyticAt ℂ (u i) 0) ∧ (∀i,u i 0≠0) ∧
    (∀ᶠt in 𝓝 0,Torus t→∃p∈W,p.2=fun i=>chartMonomial C u i t) ∧
    ∃ᶠz in 𝓝 (0:Vec (d+1)),z j=0 ∧ (∀l,l≠j→z l≠0) ∧ normedVolume P C u z≠0

/-- Hereditary one-divisor step on an *actual* variety: the reduced
volume is nonzero on an actual immersion of an irreducible algebraic
variety of exact dimension d, and every transverse residual plane can be
lifted with its determinant intact. -/
theorem descent (M:Model W (d+1)) (pl:Planes W (d+1)) (P:Matrix (Fin (d+1)) (Fin n) ℂ)
    (one:OneFace W P):
    ∃(a:Row n) (Q:Matrix (Fin d) (Fin n) ℂ) (Y:Set (Point n)),
      Model Y d ∧ Planes Y d ∧ Live Y Q ∧
      (∀w∈Trop Y,∀ᶠt:ℝ in atTop,t•direction a+w∈Trop W) ∧
      ∀D:Rows n d,(Q*castOrders D).det≠0→(P*castOrders (appendOrders a D)).det≠0:=by
  obtain ⟨C,u,j,au,nu,inc,face⟩:=one
  let a:Row n:=fun i=>C i j
  let A:Rows n 0:=fun _=>Fin.elim0
  have pk:P*castOrders A=0:=by ext _ i;exact Fin.elim0 i
  obtain ⟨Q,_,_,kill,frame,vol⟩:=order_and_face_nonzero P A pk C j u au nu face
  obtain ⟨z,hz,_,nv⟩:=face.exists
  have non:=normed_nonzero_column P C u z j hz nv
  obtain ⟨i,ai⟩:∃i,a i≠0:=by
    by_contra! none;apply non
    have eq:(fun i=>(C i j:ℂ))=0:=by ext i;change (a i:ℂ)=0;rw [none,Int.cast_zero]
    rw [eq,mulVec_zero]
  obtain ⟨U,an,un,into,pow⟩:=center_face C u j au nu inc Q vol
  obtain ⟨g,ag,g0,ng,v,av,norm,yc,yi,fixed,initials,within⟩:=normalize_residue_gen M a i ai U an un into
  let Y:=toric (space v)
  have nz:Torus (v 0):=fun l=>by simpa [norm,g0,plane0] using un l
  let raw(l:Fin n)(x:Vec d):=U (plane x) l
  have aU(l):AnalyticAt ℂ (raw l) 0:=
    AnalyticAt.comp (f:=plane) (g:=fun t=>U t l) (by rw [plane0];exact analyticAt_pi_iff.mp an l) plane_an
  let h(_:Fin (0+1))(x:Vec d):=(g x)⁻¹
  have same:(fun i t=>v t i)=gauge (appendOrders a A) h raw:=by
    ext l t
    simp [norm,StrictCone.gauge,h,raw,appendOrders,monMap,chi,Fin.prod_univ_succ,mul_comm]
  have form:invariantForm Q (fun i t=>v t i) 0 axis≠0:=by
    rw [same,invariantForm_gauge Q (appendOrders a A) kill h raw 0 (fun i=>(aU i).differentiableAt)
      (fun _=>(ag.fun_inv (ng _)).differentiableAt) (fun i=>by simpa [raw,plane0] using un i) (fun _=>inv_ne_zero (ng _))]
    exact pow
  obtain ⟨S,rank,cover⟩:=pl
  obtain ⟨high,lower⟩:=normalized_bound M yc yi a i ai (un i) fixed initials S rank cover
  have low:=immersed_dim v av nz (form_injective Q v 0 av form)
  refine ⟨a,Q,Y,⟨yc,yi,⟨0,fun _ h=>h.1⟩,low,high⟩,lower,
    ⟨v,av,nz,within.mono (fun t ht=>⟨(0,v t),ht,rfl⟩),form⟩,
    initial_star M.closed M.irred yc yi a initials,?_⟩
  intro D nd
  apply (frame (appendOrders a D) 0 (fun _=>rfl)).mpr
  have eq:faceOrders (appendOrders a D) 0=D:=by ext i l;simp [faceOrders,orient,appendOrders]
  rwa [eq]

end EAC.ResultI.Toric16.General16
end
