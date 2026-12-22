module
public import StrictRegularGaugeAtlas15
@[expose] public section
noncomputable section
open Set Filter Topology Matrix Module
namespace EAC.ResultI.StrictCone.Atlas15
variable {d n k : ℕ}

def stripAt (C:Rows n (d+1)) (u:Fin n→Vec (d+1)→ℂ) (j:Fin (d+1)) (i:Fin n) (x:Vec (d+1)) :=
  u i x*monMap (faceOrders C j) (facePoint j x) i

theorem factor_at (C:Rows n (d+1)) (u:Fin n→Vec (d+1)→ℂ) (j:Fin (d+1)) (i:Fin n) (x:Vec (d+1)) :
    chartMonomial C u i x = x j^(C i j)*stripAt C u j i x := by
  let f:=fun l:Fin (d+1)=>x l ^ C i l
  have p : (∏l,f l) = ∏ l, f (orient j l) := (Equiv.prod_comp (orient j) f).symm
  change u i x*(∏l,f l)=_
  rw [p,Fin.prod_univ_succ]
  simp only [stripAt,monMap,chi,faceOrders,facePoint,f,show orient j 0=j from Equiv.swap_apply_left ..]
  ring

@[simp] theorem stripAt_face (C:Rows n (d+1)) (u:Fin n→Vec (d+1)→ℂ) (j:Fin (d+1)) (i:Fin n) (y:Vec d) :
    stripAt C u j i (faceLift j y)=chartMonomial (faceOrders C j) (faceUnits u j) i y := by
  rw [stripAt,proj_faceLift];rfl

theorem stripAt_continuous (C:Rows n (d+1)) (u:Fin n→Vec (d+1)→ℂ) (j:Fin (d+1))
    (i:Fin n) (x:Vec (d+1)) (cu:ContinuousAt (u i) x) (tor:Torus (facePoint j x)) :
    ContinuousAt (stripAt C u j i) x :=
  cu.mul ((analytic_monMap_at (faceOrders C j) i (facePoint j x) tor).continuousAt.comp ((faceProj j).continuous.continuousAt))

/-- Cancel a divisor with integral order of either sign, without picking
a transverse line in the source chart or imposing transversality on the
other ambient axes of either chart. -/
theorem trace_common_tori (φ:OpenPartialHomeomorph (Vec (d+1)) (Vec (d+1))) (x:Vec (d+1)) (xs:x∈φ.source)
    (C D:Rows n (d+1)) (u v:Fin n→Vec (d+1)→ℂ) (j l:Fin (d+1)) (ord:∀i,D i l=C i j)
    (A:Rows n k) (h:Fin k→Vec (d+1)→ℂ) (b:Vec (d+1)→ℂ)
    (cu:∀i,ContinuousAt (u i) x) (cv:∀i,ContinuousAt (v i) (φ x))
    (hU:∀a,ContinuousAt (h a) x ∧ h a x≠0) (bU:ContinuousAt b x ∧ b x≠0)
    (src:Torus (facePoint j x)) (dst:Torus (facePoint l (φ x)))
    (bf:∀ᶠ z in 𝓝 x,φ z l = z j*b z)
    (eq:∀ᶠ z in 𝓝 x,Torus z→Torus (φ z)→∀i,chartMonomial C u i z=gauge A h (fun a=>chartMonomial D v a ∘ φ) i z) :
    ∀i,stripAt C u j i x=stripAt D v l i (φ x)*(b x)^(C i j)*monMap A (fun a=>h a x) i := by
  intro i
  let f:=stripAt C u j i
  let g:=fun z=>stripAt D v l i (φ z)*(b z)^(C i j)*monMap A (fun a=>h a z) i
  have cg : ContinuousAt g x :=
    (((stripAt_continuous D v l i _ (cv i) dst).comp (φ.continuousAt xs)).mul
      (bU.1.zpow₀ _ (Or.inl bU.2))).mul
      ((analytic_monMap_at A i _ (fun a=>(hU a).2)).continuousAt.comp (continuousAt_pi.mpr (fun a=>(hU a).1)))
  apply extend_common_tori φ x xs f g (stripAt_continuous C u j i _ (cu i) src) cg
  filter_upwards [bf,eq] with z bz ez tz uz
  have p:=ez tz uz i
  rw [gauge,Function.comp_apply,factor_at C u j i z,factor_at D v l i (φ z),bz,ord i,mul_zpow] at p
  apply mul_left_cancel₀ (zpow_ne_zero (C i j) (tz j))
  dsimp [f,g]
  linear_combination p

end EAC.ResultI.StrictCone.Atlas15
end
