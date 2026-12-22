module
public import StrictUnconditionalChow15
@[expose] public section
noncomputable section
open Set Algebra MvPolynomial
open scoped Classical
namespace EAC.ResultI.Return14
variable {a n:ℕ}
theorem onto_open {R S:Type} [CommRing R] [IsDomain R] [Algebra ℂ R] [Algebra.FiniteType ℂ R] [IsNoetherianRing R]
    [CommRing S] [IsDomain S] [Algebra ℂ S] [Algebra.FiniteType ℂ S] (f:R→ₐ[ℂ]S) (inj:Function.Injective f) :
    ∃h:R,h≠0 ∧∀τ:R→ₐ[ℂ]ℂ,τ h≠0 →∃ω:S→ₐ[ℂ]ℂ,ω.comp f=τ := by
  have allS:PlaceConstructible S (fun _=>True):=⟨univ,.univ,fun _=>by simp⟩
  obtain ⟨X,c,e⟩:=allS.image f
  have dense (h:R) (nh:h≠0):∃τ:R→ₐ[ℂ]ℂ,τ h≠0 ∧ placePoint τ∈X := by
    obtain ⟨ω,nω⟩:=affine_nonzero_place S (f h) (fun no=>nh (inj (no.trans f.map_zero.symm)))
    exact ⟨ω.comp f,nω,(e _).mp ⟨ω,trivial,rfl⟩⟩
  obtain ⟨h,nh,good⟩:=principal_of_generic c (generic_of_dense c dense)
  exact ⟨h,nh,fun τ live=>by obtain ⟨ω,_,eq⟩:=(e τ).mpr (good τ live);exact ⟨ω,eq⟩⟩

theorem base_generically_onto (Y:Set (Vec (a+n))) (pr:ClosedPrime Y) :
    let B:=affineBase (a:=a) (n:=n) Y
    ∃h:CoordRing B,h≠0 ∧∀τ:CoordRing B→ₐ[ℂ]ℂ,τ h≠0 → (baseFibre Y (baseSlot B τ)).Nonempty := by
  let B:=affineBase (a:=a) (n:=n) Y
  let S:=CoordRing Y
  let R:=CoordRing B
  letI : (coordIdeal B).IsPrime:=coordPrime B (base_hull_prime Y pr)
  letI : (coordIdeal Y).IsPrime:=coordPrime Y pr
  letI : Algebra.FiniteType ℂ R:=Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ (coordIdeal B)) (Ideal.Quotient.mkₐ_surjective ℂ _)
  letI : Algebra.FiniteType ℂ S:=Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ (coordIdeal Y)) (Ideal.Quotient.mkₐ_surjective ℂ _)
  let f:=coordinatePull B Y (projects_hull Y)
  letI : Algebra R S:=f.toRingHom.toAlgebra
  letI : IsScalarTower ℂ R S:=IsScalarTower.of_algebraMap_eq fun x=>(f.commutes x).symm
  obtain ⟨h,nh,good⟩:=onto_open f (base_hull_injective Y)
  refine ⟨h,nh,fun τ live=>?_⟩
  obtain ⟨ω,eq⟩:=good τ live
  rw [←actual_relative_image B Y (projects_hull Y) pr τ]
  exact ⟨_,ω,eq,rfl⟩

theorem rational_chow_open (Y:Set (Vec (a+n))) (pr:ClosedPrime Y) :
    let B:=affineBase (a:=a) (n:=n) Y
    ∃d m:ℕ,∃w:HExp (d+1) (n+1) m,∃A Q:Fin m→CoordRing B,∃h:CoordRing B,h≠0 ∧
    ∀τ:CoordRing B→ₐ[ℂ]ℂ,τ h≠0 →
    let X:=baseFibre Y (baseSlot B τ)
    let c:=fun j=>τ (A j)/τ (Q j)
    X.Nonempty ∧ PureFibre X d ∧ (∀j,τ (Q j)≠0) ∧ (∀j,c j≠0 ↔ A j≠0) ∧ (∃H,HEval w c H≠0) ∧
    ∀H,HEval w c H=0 ↔ ∃p∈projectiveLocus X, ‖p‖=1 ∧ Through H p := by
  let B:=affineBase (a:=a) (n:=n) Y
  letI : (coordIdeal B).IsPrime:=coordPrime B (base_hull_prime Y pr)
  obtain ⟨d,m,w,A,Q,h,nh,ok⟩:=actual_rational_chow (a:=a) (n:=n) Y pr
  obtain ⟨g,ng,mem⟩:=base_generically_onto (a:=a) (n:=n) Y pr
  let p (j:Fin m):=if A j=0 then 1 else A j
  have nz (j:Fin m) : p j≠0:=by by_cases e:A j=0 <;> simp [p,e]
  refine ⟨d,m,w,A,Q,h*g*∏j,p j,mul_ne_zero (mul_ne_zero nh ng) (Finset.prod_ne_zero_iff.mpr (fun j _=>nz j)),fun τ live=>?_⟩
  rw [map_mul,map_mul,map_prod] at live
  have low:=left_ne_zero_of_mul live
  obtain ⟨pureX,den,ne,hit⟩:=ok τ (left_ne_zero_of_mul low)
  refine ⟨mem τ (right_ne_zero_of_mul low),pureX,den,fun j=>?_,ne,hit⟩
  by_cases e:A j=0
  · simp [e]
  · have nτ:τ (p j)≠0:=Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul live) j (Finset.mem_univ _)
    simp only [p,if_neg e] at nτ
    exact ⟨fun _=>e,fun _=>div_ne_zero nτ (den j)⟩
end EAC.ResultI.Return14
end
