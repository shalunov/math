module
public import StrictDescentStep16
public import StrictLiftVolume15
@[expose] public section
noncomputable section
open Set Filter Topology Module Matrix
open scoped Classical
namespace EAC.ResultI.Toric16.General16
open StrictCone StrictCone.Star16
variable {n d:ℕ}

/-- Exact single-divisor analytic input. Does not ask for a model of lower
strata, a flag, or independence of any final collection of orders. -/
def TraceFace (n:ℕ):Prop:=∀ (d:ℕ) (W:Set (Point n)) (P:Matrix (Fin (d+1)) (Fin n) ℂ),
    Model W (d+1)→Live W P→OneFace W P

theorem appended_range (a:Row n) (D:Rows n d):
    (realRows (appendOrders a D)).range=(ℝ ∙ direction a)⊔(realRows D).range:=by
  let L:=realRows (appendOrders a D)
  have eq(x:WeightCone (d+1)):L x=(-x 0)•direction a + realRows D (Fin.tail x):=by
    ext i
    simp [L,realRows_coord,wt,appendOrders,Fin.sum_univ_succ,direction,Fin.tail,mul_comm]
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    rw [eq]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ((ℝ ∙ direction a).smul_mem _ (Submodule.mem_span_singleton_self _)))
      (Submodule.mem_sup_right ⟨_,rfl⟩)
  apply sup_le
  · apply Submodule.span_le.mpr
    rintro _ (rfl: _=direction a)
    use Fin.cons (-1) (0:WeightCone d)
    change L _=_
    rw [eq]
    simp
  rintro _ ⟨x,rfl⟩
  use Fin.cons 0 x
  change L _=_
  rw [eq];simp

/-- Genuine arbitrary-dimensional integer order flag transverse to P:
its entire relatively open top-dimensional patch lies inside the actual
tropicalization. Does not presume a common global smooth alteration. -/
theorem flags (trace:TraceFace n) (d:ℕ) (W:Set (Point n)) (M:Model W d) (pl:Planes W d)
    (P:Matrix (Fin d) (Fin n) ℂ) (live:Live W P):
    ∃C:Rows n d,(P*castOrders C).det≠0 ∧ ∃U:Set (realRows C).range,IsOpen U ∧ U.Nonempty ∧ ∀x∈U,(x:WeightCone n)∈Trop W:=by
  induction d generalizing W with
  | zero=>
    let C:Rows n 0:=fun _=>Fin.elim0
    refine ⟨C,by simp,univ,isOpen_univ,univ_nonempty,?_⟩
    intro x _
    obtain ⟨v,hv⟩:=x.property
    have z:v=0:=Subsingleton.elim _ _
    rw [z,map_zero] at hv
    exact hv ▸ zero_trop M.irred.1 M.closed.1
  | succ d ih=>
    obtain ⟨a,Q,Y,my,py,ly,st,det⟩:=descent M pl P (trace d W P M live)
    obtain ⟨D,dn,U,uo,un,ud⟩:=ih Y my py Q ly
    obtain ⟨O,oo,non,into⟩:=lifted_patch M.closed M.irred (direction a) (realRows D).range U uo un
      (fun x hx=>st _ (ud x hx))
    refine ⟨appendOrders a D,det D dn,?_⟩
    rw [appended_range];exact ⟨O,oo,non,into⟩

theorem live_of_tangent {W:Set (Point n)} (wc:ClosedG W) (P:Matrix (Fin d) (Fin n) ℂ)
    (w:Point n) (hw:w∈W) (s:Vec d→Vec n) (p:Vec d) (a:AnalyticAt ℂ s p)
    (inc:∀ᶠv in 𝓝 p,Mero.moved w (s p) (s v)∈W) (det:(P*(fderiv ℂ s p).toLinearMap.toMatrix').det≠0):Live W P:=by
  let tr(z:Vec d):=p+z
  have z:tr 0=p:=add_zero _
  have dt:HasFDerivAt tr (ContinuousLinearMap.id ℂ _) 0:=by simpa [tr] using (hasFDerivAt_id (𝕜:=ℂ) (0:Vec d)).const_add p
  have tha:AnalyticAt ℂ tr 0:=analyticAt_const.add analyticAt_id
  have atp:=translatedExpo_analytic w s p a
  let g:=translatedExpo w s p ∘ tr
  refine ⟨g,AnalyticAt.comp (f:=tr) (g:=translatedExpo w s p) (by rw [z];exact atp) tha,
    by simpa [g,z] using wc.1 w hw,?_,?_⟩
  · have tn:Tendsto tr (𝓝 0) (𝓝 p):=by simpa only [z] using tha.continuousAt.tendsto
    exact (tn.eventually inc).mono (fun t h=>⟨_,h,rfl⟩)
  have eq:=invariantForm_pullback P (fun i t=>translatedExpo w s p t i) tr 0 axis
    (fun i=>by rw [z];exact (analyticAt_pi_iff.mp atp i).differentiableAt) dt.differentiableAt
  change invariantForm P (fun i=>(fun t=>translatedExpo w s p t i)∘tr) 0 axis≠0
  rw [eq,z,dt.fderiv]
  exact (translatedExpo_volume P w (wc.1 w hw) s p a.differentiableAt).trans_ne det

end EAC.ResultI.Toric16.General16
end
