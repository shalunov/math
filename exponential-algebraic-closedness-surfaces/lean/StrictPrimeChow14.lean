module
public import StrictActualChowVector14
@[expose] public section
noncomputable section
open Set MvPolynomial Algebra
open scoped Classical
namespace EAC.ResultI.Return14
variable {n d : ℕ}

theorem prime_chow (Y : Set (Vec n)) (pr : ClosedPrime Y) (low : AtLeast Y id d) (up : ¬AtLeast Y id (d+1)) :
    ∃F : MvPolynomial (AllPlanes d n) ℂ,Prime F ∧ (∀P, incEval Y P=0 ↔ F∣P) ∧
    ∀H : HBlocks (d+1) (n+1), eval (toCoeff H) F=0 ↔ ∃p∈projectiveLocus Y,Through H p := by
  obtain ⟨F,pF,gen⟩:=principal_incidence Y pr low up
  obtain ⟨Q,pQ,hit⟩:=actual_incidence_polynomial Y pr low up
  have qvan : incEval Y Q=0 := by
    apply (incEval_eq_zero Y Q).mpr
    intro y hy W
    simpa only [coeff_rows] using (hit (planeRows (allObserved W y))).mpr
      ⟨affineRay y,subset_closure ⟨y,hy,rfl⟩,affine_incidence W y⟩
  have asc:=pF.irreducible.associated_of_dvd pQ.irreducible ((gen Q).mp qvan)
  exact ⟨Q,pQ,fun P=>(gen P).trans asc.dvd_iff_dvd_left,hit⟩
end EAC.ResultI.Return14
end
