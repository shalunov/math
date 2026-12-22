module
public import StrictHereditaryResidue16
public import StrictAnalyticRankChart15
public import StrictGaugeFlux15
@[expose] public section
noncomputable section
open Set Filter Topology Module MvPolynomial
open scoped Classical
namespace EAC.ResultI.Toric16.General16
open StrictCone StrictCone.Star16 Normal14 Return14 Toric16.Residue
variable {n d:ℕ} {Y:Set (Vec n)}

/-- A full-rank analytic family carried by an affine variety forces at least
that many algebraically independent functions in its coordinate ring.
Proof uses a linear left inverse on the tangent and analytic open mapping. -/
theorem immersed_degree (g:Vec d→Vec n) (p:Vec d) (an:AnalyticAt ℂ g p)
    (inj:Function.Injective (fderiv ℂ g p)) (within:∀ᶠt in 𝓝 p,g t∈Y):
    (d:Cardinal)≤Algebra.trdeg ℂ (CoordRing Y):=by
  classical
  let L:=fderiv ℂ g p
  obtain ⟨P,one,_⟩:=generalized_inverse L
  let G:=P∘g
  have ag:AnalyticAt ℂ G p:=(P.analyticAt _).comp an
  have dg:fderiv ℂ G p=P.comp L:=(P.hasFDerivAt.comp p an.differentiableAt.hasFDerivAt).fderiv
  have right(x):P (L x)=x:=inj (one x)
  have iG:Function.Injective (fderiv ℂ G p):=by
    rw [dg];intro x y eq;exact (right x).symm.trans (eq.trans (right y))
  obtain ⟨h,ah,le,ri⟩:=analytic_inverse_germ ag iG
  have hp:h (G p)=p:=le.self_of_nhds
  have th:Tendsto h (𝓝 (G p)) (𝓝 p):=by simpa only [hp] using ah.continuousAt.tendsto
  have poly(i:Fin d):Poly (fun z=>P z i):=poly_linear ((LinearMap.proj i).comp P.toLinearMap)
  choose Q q using fun i=>as_polynomial (poly i)
  let a(i:Fin d):CoordRing Y:=Ideal.Quotient.mk _ (Q i)
  have ev(i:Fin d)(y)(hy:y∈Y):atPoint Y y hy (a i)=P y i:=by
    change aeval y (Q i)=_;rw [aeval_eq_eval,←q]
  have independent:AlgebraicIndependent ℂ a:=by
    apply algebraicIndependent_iff.mpr
    intro Z zero
    have near:(fun v:Vec d=>eval v Z)=ᶠ[𝓝 (G p)] 0:=by
      filter_upwards [th.eventually within,ri] with v hv eq
      have e:=congrArg (atPoint Y _ hv) zero
      change (atPoint Y _ hv) (aeval a Z)=(atPoint Y _ hv) 0 at e
      rw [MvPolynomial.comp_aeval_apply,map_zero] at e
      change aeval (fun i=>atPoint Y _ hv (a i)) Z=0 at e
      simp only [ev,aeval_eq_eval] at e
      exact eq ▸ e
    apply MvPolynomial.funext;intro v;rw [map_zero]
    exact (show AnalyticOnNhd ℂ (fun y:Vec d=>eval y Z) univ from fun y _=>polynomial_analytic Z y).eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const isPreconnected_univ (mem_univ (G p)) near (mem_univ v)
  simpa using independent.cardinalMk_le_trdeg

theorem immersed_dim (g:Vec d→Vec n) (an:AnalyticAt ℂ g 0)
    (nz:Torus (g 0)) (inj:Function.Injective (fderiv ℂ g 0)):
    AtLeast (toric (space g)) Prod.snd d:=by
  have low:AtLeast (space g) id d:=by
    cases d with
    | zero=>
      refine ⟨⟨Fin.elim0,fun i=>Fin.elim0 i⟩,?_⟩
      intro f _ h x
      exact (congrArg f (Subsingleton.elim x _)).trans (h (g 0) (nearby g).self_of_nhds)
    | succ k=>
      by_contra hi
      have large:=immersed_degree g 0 an inj (nearby g)
      have small:=coordinate_degree _ (prime g an) hi
      have :=Nat.cast_le.mp (large.trans small)
      omega
  obtain ⟨e,dom⟩:=low
  refine ⟨e,fun f af van=>dom f af ?_⟩
  intro z hz
  have test:Poly (fun x:Vec n=>f (fun i=>x (e i))):=af.comp _ (fun i=>.x _)
  apply (germ_iff g test).mpr _ z hz
  obtain ⟨_,_,_,mem⟩:=germ_toric g an nz
  exact mem.mono (fun t ht=>van (0,g t) ht)

end EAC.ResultI.Toric16.General16
end
