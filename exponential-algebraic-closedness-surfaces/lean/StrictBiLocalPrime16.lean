module
public import StrictBiChartLocus16
public import ProjectiveChartBirational15
@[expose] public section
noncomputable section
open Set MvPolynomial
open scoped Classical
namespace EAC.ResultI.Weighted15.BiProjective16
open Return14 StrictInitial
variable {n m:ℕ}

theorem regular_representative (Y:Set (Vec n))(v:CoordRing Y):
    ∃f:Vec n→ℂ,Continuous f ∧∀y,∀hy:y∈Y,f y=atPoint Y y hy v:=by
  obtain ⟨P,rfl⟩:=Ideal.Quotient.mk_surjective v
  exact ⟨fun y=>MvPolynomial.eval y P,P.continuous_eval,fun y hy=>(congrFun (MvPolynomial.aeval_eq_eval y) P).symm⟩

def avoid {A:Type} [CommRing A] [Algebra ℂ A](ω:A→ₐ[ℂ]ℂ)(q:A):Submonoid A where
  carrier:={u|∃v:A,∃d:ℕ,ω v≠0 ∧ u=v*q^d}
  one_mem':=⟨1,0,by simp,by simp⟩
  mul_mem':=by rintro x y ⟨v,d,nv,rfl⟩ ⟨w,e,nw,rfl⟩;exact ⟨v*w,d+e,by rw [map_mul];exact mul_ne_zero nv nw,by rw [pow_add];ring⟩

theorem mixed_prime (Y:Set (Vec n))(y:Vec n)(hy:y∈Y)(a b:Fin n)
    (approx:y∈closure {x∈Y|x a=0 ∧ x b≠0}):
    ∃P:Ideal (CoordRing Y),P.IsPrime ∧ variableAt Y a∈P ∧ variableAt Y b∉P ∧ P≤RingHom.ker (atPoint Y y hy).toRingHom:=by
  let ω:=atPoint Y y hy
  let s:=variableAt Y a;let q:=variableAt Y b
  let h:=avoid ω q
  have dis:Disjoint ((Ideal.span {s}:Ideal (CoordRing Y)):Set _) (↑h:Set (CoordRing Y)):=by
    apply Set.disjoint_left.mpr
    rintro u su ⟨v,d,nv,e⟩
    obtain ⟨w,ew⟩:=Ideal.mem_span_singleton.mp su
    obtain ⟨f,cf,read⟩:=regular_representative Y v
    have van:f y=0:=by
      apply (closure_minimal (s:={x∈Y|x a=0 ∧ x b≠0}) (t:={x|f x=0}) ?_ (isClosed_eq cf continuous_const)) approx
      rintro x ⟨xy,zero,ne⟩
      have z:=congrArg (atPoint Y x xy) (e.symm.trans ew)
      simp only [map_mul,map_pow] at z
      simp only [s,q,atPoint_var] at z
      rw [zero,zero_mul] at z
      exact (read x xy).trans ((mul_eq_zero.mp z).resolve_right (pow_ne_zero _ ne))
    exact nv ((read y hy).symm.trans van)
  obtain ⟨P,pp,sub,ds⟩:=Ideal.exists_le_prime_disjoint (Ideal.span {s}) h dis
  have qq:q∈h:=⟨1,1,by simp,by simp⟩
  refine ⟨P,pp,sub (Ideal.mem_span_singleton_self s),fun y=>Set.disjoint_left.mp ds y qq,?_⟩
  intro v vp;by_contra nf
  exact Set.disjoint_left.mp ds vp (show v∈h from ⟨v,0,nf,by simp⟩)
end EAC.ResultI.Weighted15.BiProjective16
end
