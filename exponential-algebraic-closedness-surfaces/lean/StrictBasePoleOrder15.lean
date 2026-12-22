module
public import StrictRationalFreeze15
public import StrictAffineDegree14
@[expose] public section
noncomputable section
open Set Filter Topology Metric MvPolynomial Algebra
namespace EAC.ResultI.StrictCone.Freeze15
open Return14
variable {d a:ℕ} {x:Vec (d+1)}

theorem FinitePole.of_analytic {f:Vec (d+1)→ℂ} (a:AnalyticAt ℂ f x) : FinitePole f x :=
  ⟨0,f,a,by simp⟩

theorem FinitePole.mul {f g:Vec (d+1)→ℂ} (F:FinitePole f x) (G:FinitePole g x) :
    FinitePole (fun z=>f z*g z) x := by
  obtain ⟨a,u,au,hu⟩:=F;obtain ⟨b,v,av,hv⟩:=G
  refine ⟨a+b,fun z=>u z*v z,au.fun_mul av,?_⟩
  filter_upwards [hu,hv] with z h1 h2 z0;rw [←h1 z0,←h2 z0,pow_add];ring

theorem FinitePole.add {f g:Vec (d+1)→ℂ} (F:FinitePole f x) (G:FinitePole g x) :
    FinitePole (fun z=>f z+g z) x := by
  obtain ⟨a,u,au,hu⟩:=F;obtain ⟨b,v,av,hv⟩:=G
  have at0:AnalyticAt ℂ (fun z:Vec (d+1)=>z 0) x:=(ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _:Fin (d+1)=>ℂ) 0).analyticAt _
  refine ⟨a+b,fun z=>(z 0)^b*u z+(z 0)^a*v z,((at0.fun_pow b).fun_mul au).fun_add ((at0.fun_pow a).fun_mul av),?_⟩
  filter_upwards [hu,hv] with z h1 h2 z0;rw [←h1 z0,←h2 z0,pow_add];ring

theorem FinitePole.polynomial {σ:Type} (Y:Vec (d+1)→σ→ℂ) (pole:∀i,FinitePole (fun z=>Y z i) x)
    (P:MvPolynomial σ ℂ) : FinitePole (fun z=>eval (Y z) P) x := by
  induction P using MvPolynomial.induction_on with
  | C c=>simpa using (FinitePole.of_analytic (analyticAt_const (𝕜:=ℂ) (v:=c) (x:=x)))
  | add p q hp hq=>simpa using hp.add hq
  | mul_X p j hp=>simpa using hp.mul (pole j)

theorem coordinate_poles (B:Set (Vec a)) (τ:Vec (d+1)→CoordRing B→ₐ[ℂ]ℂ)
    (pole:∀i,FinitePole (fun z=>τ z (variableAt B i)) x) (q:CoordRing B) :
    FinitePole (fun z=>τ z q) x := by
  obtain ⟨P,rfl⟩:=Ideal.Quotient.mk_surjective q
  have eq (z:Vec (d+1)) : (τ z).comp (Ideal.Quotient.mkₐ ℂ (coordIdeal B))=aeval (fun i=>τ z (variableAt B i)) := by
    ext i;simp [variableAt]
  have es (z:Vec (d+1)):=DFunLike.congr_fun (eq z) P
  change ∀z,τ z (Ideal.Quotient.mk _ P) = aeval _ P at es
  simp_rw [es,aeval_eq_eval]
  exact FinitePole.polynomial _ pole P

/-- A nonzero regular function on B cannot vanish throughout a punctured
neighborhood when every such parameter neighborhood has Zariski-dense
image in B. This states density with the actual separated coordinate ring. -/
theorem active_of_dense_image (B:Set (Vec a)) (τ:Vec (d+1)→CoordRing B→ₐ[ℂ]ℂ)
    (dense:∀U∈𝓝 x,∀q:CoordRing B,(∀z∈U,z 0≠0→τ z q=0)→∀y,∀hy:y∈B,atPoint B y hy q=0)
    (q:CoordRing B) (nz:q≠0) : ActiveGerm (fun z=>τ z q) x := by
  intro no
  apply nz
  apply points_separate
  apply dense {z | ¬(z 0≠0 ∧ τ z q≠0)} no
  intro z hz z0;by_contra h;exact hz ⟨z0,h⟩

/-- The needed algebraic pullback package: arbitrary finitely many nonzero
coordinate-ring functions simultaneously, not just a chosen primitive
algebraic family, with polynomial pole bounds following from coordinates. -/
theorem coordinate_orders {J:Type} [Fintype J] (B:Set (Vec a)) (τ:Vec (d+1)→CoordRing B→ₐ[ℂ]ℂ)
    (v:Fin d→ℝ) (pole:∀i,FinitePole (fun z=>τ z (variableAt B i)) (center v))
    (dense:∀U∈𝓝 (center v),∀q:CoordRing B,(∀z∈U,z 0≠0→τ z q=0)→∀y,∀hy:y∈B,atPoint B y hy q=0)
    (q:J→CoordRing B) (non:∀j,q j≠0) :
    ∃k:J→ℤ,∃u:J→Vec (d+1)→ℂ,∃ᶠ b in 𝓝 v,∀j,OrderUnit (fun z=>τ z (q j)) (center b) (k j) (u j) :=
  meromorphic_orders v _ (fun j=>coordinate_poles B τ pole _) (fun j=>active_of_dense_image B τ dense _ (non j))

end EAC.ResultI.StrictCone.Freeze15
end
