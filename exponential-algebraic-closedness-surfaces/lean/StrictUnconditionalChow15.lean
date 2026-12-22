module
public import StrictActualPurity15
@[expose] public section
noncomputable section
open Set Algebra MvPolynomial
open scoped Classical
namespace EAC.ResultI.Return14
variable {a n : ℕ}
/-- Unconditional actual-family rational projective records, relative dimension and
generic purity for every irreducible affine total space, over its ACTUAL projection
closure. No flatness, preassigned Chow form, purity or normalization hypothesis. -/
theorem actual_rational_chow (Y:Set (Vec (a+n))) (pr:ClosedPrime Y) :
    let B:=affineBase (a:=a) (n:=n) Y
    ∃d m:ℕ,∃w:HExp (d+1) (n+1) m,∃A Q:Fin m→CoordRing B,∃h:CoordRing B,h≠0 ∧
    ∀τ:CoordRing B→ₐ[ℂ]ℂ,τ h≠0 →
    let X:=baseFibre Y (baseSlot B τ)
    let c:=fun j=>τ (A j)/τ (Q j)
    PureFibre X d ∧ (∀j,τ (Q j)≠0) ∧ (∃H,HEval w c H≠0) ∧
    ∀H,HEval w c H=0 ↔ ∃p∈projectiveLocus X, ‖p‖=1 ∧ Through H p := by
  let B:=affineBase (a:=a) (n:=n) Y
  let R:=CoordRing B
  have bp:ClosedPrime B:=base_hull_prime Y pr
  letI : (coordIdeal B).IsPrime:=coordPrime B bp
  letI : Algebra.FiniteType ℂ R:=Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ (coordIdeal B)) (Ideal.Quotient.mkₐ_surjective ℂ _)
  obtain ⟨d,t,nt,good⟩:=actual_purity_open (a:=a) (n:=n) Y pr
  have dense : DensePure d B Y := by
    intro h nh
    obtain ⟨τ,nτ⟩:=affine_nonzero_place R (h*t) (mul_ne_zero nh nt)
    rw [map_mul] at nτ
    exact ⟨τ,left_ne_zero_of_mul nτ,good τ (right_ne_zero_of_mul nτ)⟩
  obtain ⟨m,w,A,Q,g,ng,hit⟩:=rational_chow_family d B bp Y pr (projects_hull Y) dense
  refine ⟨d,m,w,A,Q,g*t,mul_ne_zero ng nt,fun τ live=>?_⟩
  rw [map_mul] at live
  have hp:=good τ (right_ne_zero_of_mul live)
  obtain ⟨den,nonzero,exactly⟩:=hit τ (left_ne_zero_of_mul live)
  exact ⟨hp,den,nonzero,exactly hp⟩
end EAC.ResultI.Return14
end
