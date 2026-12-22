module
public import StrictGenericPurity15
public import StrictActualRelativeImage15
public import StrictInitial14
@[expose] public section
noncomputable section
open Set Algebra MvPolynomial
open scoped Classical
namespace EAC.ResultI.Return14
variable {a n:ℕ}
def firstBlock (z:Vec (a+n)):Vec a:=fun i=>z (i.castAdd n)
def affineBase (Y:Set (Vec (a+n))) := StrictInitial.hull ((firstBlock (a:=a) (n:=n)) '' Y)
theorem base_hull_prime (Y:Set (Vec (a+n))) (pr:ClosedPrime Y):ClosedPrime (affineBase (a:=a) (n:=n) Y) := by
  apply StrictInitial.hull_prime (pr.1.image _)
  intro f g hf hg both
  have van (z:Vec (a+n)) (mem:z∈Y) := both (firstBlock z) ⟨z,mem,rfl⟩
  rcases pr.2.2 _ _ (hf.comp firstBlock (fun i=>Poly.x (i.castAdd n))) (hg.comp firstBlock (fun i=>Poly.x (i.castAdd n))) van with l|r
  · exact Or.inl (fun _ ⟨z,mem,e⟩=>e ▸ l z mem)
  · exact Or.inr (fun _ ⟨z,mem,e⟩=>e ▸ r z mem)
theorem projects_hull (Y:Set (Vec (a+n))) : ProjectsTo (affineBase (a:=a) (n:=n) Y) Y := fun z mem=>StrictInitial.subset_hull _ ⟨z,mem,rfl⟩
theorem base_hull_injective (Y:Set (Vec (a+n))) :
    Function.Injective (coordinatePull (affineBase (a:=a) (n:=n) Y) Y (projects_hull Y)) := by
  let B:=affineBase (a:=a) (n:=n) Y
  let g:=coordinatePull B Y (projects_hull Y)
  have kill (v:CoordRing B) (hv:g v=0) : v=0 := by
    obtain ⟨P,rfl⟩:=Ideal.Quotient.mk_surjective v
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    intro b mem
    apply mem _ (poly_eval P)
    rintro _ ⟨z,zY,rfl⟩
    have h:=congrArg (atPoint Y z zY) hv
    change atPoint Y z zY (aeval (R:=ℂ) (fun j=>variableAt Y (j.castAdd n)) P)=atPoint Y z zY 0 at h
    rw [MvPolynomial.comp_aeval_apply,map_zero] at h
    change eval (fun j:Fin a=>z (j.castAdd n)) P=0
    simpa only [Function.comp_def,atPoint_var,aeval_eq_eval] using h
  intro u v eq
  exact sub_eq_zero.mp (kill _ (by rw [map_sub,eq,sub_self]))

theorem actual_purity_open (Y:Set (Vec (a+n))) (pr:ClosedPrime Y) :
    let B:=affineBase (a:=a) (n:=n) Y
    ∃d:ℕ,∃h:CoordRing B,h≠0 ∧ ∀τ:CoordRing B→ₐ[ℂ]ℂ,τ h≠0 → PureFibre (baseFibre Y (baseSlot B τ)) d := by
  let B:=affineBase (a:=a) (n:=n) Y
  let R:=CoordRing B
  let S:=CoordRing Y
  let g:=coordinatePull B Y (projects_hull Y)
  letI : (coordIdeal B).IsPrime:=coordPrime B (base_hull_prime Y pr)
  letI : (coordIdeal Y).IsPrime:=coordPrime Y pr
  letI : Algebra R S:=g.toRingHom.toAlgebra
  letI : IsScalarTower ℂ R S:=IsScalarTower.of_algebraMap_eq (fun x=>(g.commutes x).symm)
  letI : FaithfulSMul R S:=(faithfulSMul_iff_algebraMap_injective ..).mpr (base_hull_injective Y)
  letI : Algebra.FiniteType ℂ R:=Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ (coordIdeal B)) (Ideal.Quotient.mkₐ_surjective ℂ _)
  letI : Algebra.FiniteType ℂ S:=Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ (coordIdeal Y)) (Ideal.Quotient.mkₐ_surjective ℂ _)
  obtain ⟨d,h,nh,good⟩:=normalized_generic_purity (B:=R) (S:=S) (residualVars Y) (residual_generates B Y (projects_hull Y))
  refine ⟨d,h,nh,fun τ live=>?_⟩
  rw [←actual_relative_image B Y (projects_hull Y) pr τ]
  exact good τ live
end EAC.ResultI.Return14
end
