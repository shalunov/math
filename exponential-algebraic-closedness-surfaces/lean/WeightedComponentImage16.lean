module
public import WeightedComponentGuard16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial Algebra
open scoped Classical
namespace EAC.ResultI.Weighted15
open Normal14 Return14 Count.HP.Path.Relative.Slab
variable {A:Type} [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] {n:ℕ}
theorem component_image_eq (Q:Ideal A)(c:Fin n→A):
    componentImage Q c=placeImage (fun j=>Ideal.Quotient.mk Q (c j)):=by
  ext x;constructor
  · rintro ⟨τ,mem,rfl⟩;exact ⟨Ideal.Quotient.liftₐ Q τ mem,rfl⟩
  · rintro ⟨ω,rfl⟩;refine ⟨ω.comp (Ideal.Quotient.mkₐ ℂ Q),fun f hf=>?_,rfl⟩
    change ω (Ideal.Quotient.mk Q f)=0;rw [Ideal.Quotient.eq_zero_iff_mem.mpr hf,map_zero]

theorem integral_place_prime {T:Type} [CommRing T] [IsDomain T] [Algebra ℂ T]
    (z:Fin n→T) (integral:Algebra.IsIntegral (Algebra.adjoin ℂ (range z)) T):ClosedPrime (placeImage z):=by
  let B:=Algebra.adjoin ℂ (range z)
  let b (i:Fin n):B:=⟨z i,Algebra.subset_adjoin (mem_range_self i)⟩
  letI:Algebra.FiniteType ℂ B:=Algebra.FiniteType.adjoin_of_finite (finite_range _)
  have sur:Function.Surjective (aeval (R:=ℂ) b):=by
    intro v
    have mem:v.val∈(aeval (R:=ℂ) z).range:=by rw [←Algebra.adjoin_range_eq_range_aeval];exact v.property
    obtain ⟨p,ep⟩:=mem
    refine ⟨p,Subtype.ext ?_⟩
    exact (comp_aeval_apply b B.val p).trans ep
  have e:placeImage b=placeImage z:=by
    ext x;constructor
    · rintro ⟨σ,rfl⟩
      letI:Algebra.IsIntegral B T:=integral
      obtain ⟨h,ext⟩:=integral_lift (R:=B) T Subtype.val_injective σ
      let τ:T→ₐ[ℂ]ℂ:={__:=h,commutes' k:=by change h (algebraMap ℂ T k)=_;rw [IsScalarTower.algebraMap_apply ℂ B T];exact (ext _).trans (σ.commutes k)}
      exact ⟨τ,funext (fun i=>ext (b i))⟩
    · rintro ⟨τ,rfl⟩;exact ⟨τ.comp B.val,rfl⟩
  exact e ▸ place_prime b sur

theorem normalized_dimension (Q:Ideal A)[Q.IsPrime](t:A)(tn:t≠0)(ht:t∈Q)(c:Fin n→A)
    (upper:∀m (v:Fin m→A),AlgebraicIndependent ℂ v→m≤3):¬AtLeast (componentImage Q c) id 3:=by
  rw [component_image_eq]
  rintro ⟨r,dom⟩
  let q:=Ideal.Quotient.mkₐ ℂ Q
  have ai:=(place_indep (fun j=>q (c j)) r).mp dom
  have bad:=cut_dimension q (Ideal.Quotient.mkₐ_surjective ℂ Q) tn (Ideal.Quotient.eq_zero_iff_mem.mpr ht) upper _ ai
  omega

theorem integral_component_prime (Q:Ideal A)[Q.IsPrime](c:Fin n→A)
    (integ:Algebra.IsIntegral (Algebra.adjoin ℂ (range (fun j=>Ideal.Quotient.mk Q (c j)))) (A⧸Q)):
    ClosedPrime (componentImage Q c):=component_image_eq Q c ▸ integral_place_prime _ integ
end EAC.ResultI.Weighted15
end
