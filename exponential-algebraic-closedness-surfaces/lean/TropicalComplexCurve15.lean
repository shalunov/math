module
public import TropicalCurvePlaces15
@[expose] public section
noncomputable section
open Set Metric Filter Topology Polynomial Algebra
open scoped Classical
namespace EAC.ResultI.StrictCone.Curve15
open Normal14

theorem curve_place_image {S:Type} [CommRing S] [IsDomain S] [Algebra ℂ S] [Algebra.FiniteType ℂ S]
    (dim:trdeg ℂ S=1) {ι:Type} [Fintype ι] (t:ι→S) (a:S) (an:a≠0):IsPreconnected (placeValues t a):=by
  obtain ⟨s,g,inj,int⟩:=exists_integral_inj_algHom_of_fg ℂ S
  let _ : Algebra (BP s) S := g.toRingHom.toAlgebra
  let _ : IsScalarTower ℂ (BP s) S := IsScalarTower.of_algebraMap_eq fun x=>(g.commutes x).symm
  let _ : FaithfulSMul (BP s) S := (faithfulSMul_iff_algebraMap_injective ..).mpr inj
  let _ : Algebra.IsIntegral (BP s) S:=⟨int⟩
  obtain ⟨b,hb⟩:=exists_isTranscendenceBasis ℂ (BP s)
  have eq:=hb.cardinalMk_eq_trdeg.symm.trans (hb.algebraMap_comp (A:=S)).cardinalMk_eq_trdeg
  obtain rfl:s=1:=by simpa [BP,dim] using eq
  let T:Polynomial ℂ ≃ₐ[ℂ] BP 1:=(MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).symm
  let h:=g.comp T.toAlgHom
  let _ :Algebra (Polynomial ℂ) S:=h.toRingHom.toAlgebra
  let _ :IsScalarTower ℂ (Polynomial ℂ) S:=IsScalarTower.of_algebraMap_eq fun x=>(h.commutes x).symm
  let _ :FaithfulSMul (Polynomial ℂ) S:=(faithfulSMul_iff_algebraMap_injective ..).mpr (inj.comp T.injective)
  let _ :Algebra.IsIntegral (Polynomial ℂ) S:=⟨RingHom.IsIntegral.trans T.toRingEquiv.toRingHom g.toRingHom (RingHom.isIntegral_of_surjective _ T.surjective) int⟩
  exact principal_places_connected t a an

/-- A closed irreducible curve in the actual affine torus chart, and
each nonempty principal open of it, is connected in the ordinary complex
(Euclidean) topology, including at singular points. -/
theorem affine_curve_open {n:ℕ} {V:Set (Point n)} (hc:ClosedG V) (hir:Irred V)
    (dim:trdeg ℂ (RegularRing V)=1) (p:MvPolynomial (Coord n) ℂ) (hn:∃w∈V,MvPolynomial.eval (coords w) p≠0):
    IsConnected {w∈V|MvPolynomial.eval (coords w) p≠0}:=by
  classical
  have _:(vanishing V).IsPrime:=vanishing_prime hir
  let r:=Ideal.Quotient.mk (vanishing V)
  let a:=r p * ∏i:Fin n,var V (.inr i)
  have ev (w) (hw:w∈V):residueEval w hw a = MvPolynomial.eval (coords w) p *∏i,w.2 i:=by
    simp only [a,map_mul,map_prod]
    change MvPolynomial.eval (coords w) p * ∏i,MvPolynomial.eval (coords w) (MvPolynomial.X (.inr i))=_
    simp [coords]
  have an:a≠0:=by
    obtain ⟨w,hw,nz⟩:=hn
    have nv:residueEval w hw a≠0:=(ev w hw).symm ▸ mul_ne_zero nz (Finset.prod_ne_zero_iff.mpr (fun i _=>hc.1 w hw i))
    exact fun h=>nv (h ▸ map_zero _)
  let F:(Coord n→ℂ)→Point n:=fun v=>(fun i=>v (.inl i),fun i=>v (.inr i))
  have con:Continuous F:=by unfold F;fun_prop
  have eq:F '' placeValues (var V) a={w∈V|MvPolynomial.eval (coords w) p≠0}:=by
    ext w;constructor
    · rintro ⟨_,⟨τ,nz,rfl⟩,rfl⟩
      rw [show τ a=τ (r p)*∏i,τ (var V (.inr i)) by simp [a]] at nz
      refine ⟨place_actual hc τ (fun i=>Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul nz) i (Finset.mem_univ _)),?_⟩
      exact (place_eval τ p) ▸ left_ne_zero_of_mul nz
    · rintro ⟨wv,nz⟩
      let τ:=residueEval w wv
      refine ⟨_,⟨τ,?_,rfl⟩,?_⟩
      · rw [show τ a=_ from ev w wv];exact mul_ne_zero nz (Finset.prod_ne_zero_iff.mpr (fun i _=>hc.1 w wv i))
      · apply Prod.ext <;> funext i <;> change MvPolynomial.eval (coords w) (MvPolynomial.X _) = _ <;> simp [coords]
  exact ⟨by obtain ⟨w,h,nz⟩:=hn;exact ⟨w,h,nz⟩,eq ▸ (curve_place_image dim _ _ an).image F con.continuousOn⟩

theorem toric_curve_connected {n:ℕ} {V:Set (Point n)} (hc:ClosedG V) (hir:Irred V) (fixed:∃a,∀p∈V,p.1=a)
    (one:AtLeast V Prod.snd 1) (two:¬AtLeast V Prod.snd 2):IsConnected V:=by
  have d:trdeg ℂ (RegularRing V)=1:=by simpa using dimension_of_coordinates hc hir ((coords_fixed fixed).mpr one) (fun hi=>two ((coords_fixed fixed).mp hi))
  have non:∃w∈V,MvPolynomial.eval (coords w) (1:MvPolynomial (Coord n) ℂ)≠0:=by obtain ⟨w,h⟩:=hir.1;exact ⟨w,h,by simp⟩
  simpa using affine_curve_open hc hir d 1 non

end EAC.ResultI.StrictCone.Curve15
end
