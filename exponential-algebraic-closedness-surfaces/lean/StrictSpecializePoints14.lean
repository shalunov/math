module
public import StrictComplexPlaces14
@[expose] public section
noncomputable section
open Set MvPolynomial Algebra
open scoped Classical
namespace EAC.ResultI.Return14
variable {K σ J : Type} [Field K] [Algebra ℂ K] [Fintype σ] [Fintype J]

/-- A single complex place retains any prescribed nonzero value on a finite-type integral
algebra: suitable both for algebraic points and for independent transcendental coordinates. -/
theorem affine_nonzero_place (S : Type) [CommRing S] [IsDomain S] [Algebra ℂ S] [Algebra.FiniteType ℂ S]
    (a : S) (ha : a≠0) : ∃τ:S→ₐ[ℂ]ℂ,τ a≠0 := by
  obtain ⟨τ⟩:=affine_place_exists S
  obtain ⟨ω,good,_⟩:=Normal14.affine_dense τ a ha
  exact ⟨ω 0,good 0⟩

/-- Specialize one entire tuple in ANY extension of ℂ to a single complex tuple.
All its polynomial identities survive simultaneously, together with finitely many inequations. -/
theorem specialize_tuple (u : σ→K) (f : J→MvPolynomial σ ℂ) (live : ∀j,aeval u (f j)≠0) :
    ∃v : σ→ℂ,(∀P : MvPolynomial σ ℂ,aeval u P=0 → eval v P=0) ∧ ∀j,eval v (f j)≠0 := by
  let S:=Algebra.adjoin ℂ (range u)
  have fg : S.FG := ⟨Finset.univ.image u,by simp [S]⟩
  letI : Algebra.FiniteType ℂ S:=S.fg_iff_finiteType.mp fg
  let z (i:σ) : S := ⟨u i,Algebra.subset_adjoin (mem_range_self i)⟩
  have e (P : MvPolynomial σ ℂ) : S.val (aeval z P)=aeval u P := comp_aeval_apply _ _ _
  have non (j:J) : aeval z (f j)≠0 := by intro no; apply live j; rw [←e,no,map_zero]
  obtain ⟨ω,hω⟩:=affine_nonzero_place S (∏j,aeval z (f j)) (Finset.prod_ne_zero_iff.mpr fun j _=>non j)
  let v (i:σ):=ω (z i)
  have ev (P : MvPolynomial σ ℂ):ω (aeval z P)=eval v P := comp_aeval_apply _ _ _
  refine ⟨v,fun P van=>?_,fun j=>?_⟩
  · have va : aeval z P=0 := Subtype.ext ((e P).trans van)
    rw [←ev,va,map_zero]
  · rw [map_prod] at hω
    rw [←ev]
    exact Finset.prod_ne_zero_iff.mp hω j (Finset.mem_univ j)
end EAC.ResultI.Return14
end
