module
public import StrictFibreRank15
@[expose] public section
noncomputable section
open Set Algebra MvPolynomial Cardinal
open scoped Classical
namespace EAC.ResultI.Return14
variable {a n : ℕ}
/-- A full projective hyperplane-incidence record with rational coefficients on a named base. -/
structure ChowData (B:Set (Vec a)) (n:ℕ) where
  d : ℕ
  m : ℕ
  w : HExp (d+1) (n+1) m
  A : Fin m→CoordRing B
  Q : Fin m→CoordRing B
def ChowData.valid {B:Set (Vec a)} (c:ChowData B n) (Y:Set (Vec (a+n))) (τ:CoordRing B→ₐ[ℂ]ℂ) :=
  let X:=baseFibre Y (baseSlot B τ)
  let v:=fun j=>τ (c.A j)/τ (c.Q j)
  X.Nonempty ∧ PureFibre X c.d ∧ (∀j,τ (c.Q j)≠0) ∧ (∀j,v j≠0 ↔ c.A j≠0) ∧ (∃H,HEval c.w v H≠0) ∧
    ∀H,HEval c.w v H=0 ↔ ∃p∈projectiveLocus X, ‖p‖=1 ∧ Through H p

/-- The chart dimension is EXACTLY the transcendence-degree difference, rather than
an unspecified common dimension of the nonempty good fibers. -/
theorem chow_data (Y:Set (Vec (a+n))) (pr:ClosedPrime Y) :
    let B:=affineBase (a:=a) (n:=n) Y
    ∃c:ChowData B n,trdeg ℂ (CoordRing Y)=trdeg ℂ (CoordRing B)+c.d ∧
       ∃h:CoordRing B,h≠0 ∧∀τ:CoordRing B→ₐ[ℂ]ℂ,τ h≠0 →c.valid Y τ := by
  let B:=affineBase (a:=a) (n:=n) Y
  let R:=CoordRing B
  let S:=CoordRing Y
  let f:=coordinatePull B Y (projects_hull Y)
  letI : (coordIdeal B).IsPrime:=coordPrime B (base_hull_prime Y pr)
  letI : (coordIdeal Y).IsPrime:=coordPrime Y pr
  letI : Algebra.FiniteType ℂ R:=Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ (coordIdeal B)) (Ideal.Quotient.mkₐ_surjective ℂ _)
  letI : Algebra.FiniteType ℂ S:=Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ (coordIdeal Y)) (Ideal.Quotient.mkₐ_surjective ℂ _)
  letI : Algebra R S:=f.toRingHom.toAlgebra
  letI : IsScalarTower ℂ R S:=IsScalarTower.of_algebraMap_eq (fun x=>(f.commutes x).symm)
  letI : FaithfulSMul R S:=(faithfulSMul_iff_algebraMap_injective ..).mpr (base_hull_injective Y)
  obtain ⟨d,m,w,A,Q,h,nh,good⟩:=rational_chow_open (a:=a) (n:=n) Y pr
  refine ⟨⟨d,m,w,A,Q⟩,?_,h,nh,good⟩
  apply geometric_rank_formula (B:=R) (S:=S) (d:=d) (residualVars Y) (residual_generates B Y (projects_hull Y)) h nh
  intro τ live
  rw [actual_relative_image B Y (projects_hull Y) pr τ]
  exact ⟨(good τ live).1,(good τ live).2.1⟩
end EAC.ResultI.Return14
end
