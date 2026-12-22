module
public import StrictPrimeChow14
public import StrictPureChow14
@[expose] public section
noncomputable section
open Set MvPolynomial Algebra
open scoped Classical
namespace EAC.ResultI.Return14
variable {d n : ℕ} {ι : Type} [Fintype ι]

/-- The reduced (square-free) Chow equation of a finite pure union generates the entire
affine incidence ideal, even if components repeat or the family is empty. This is the
algebraic normalization used to choose a bounded vector uniformly in varying fibers. -/
theorem reduced_chow (Y : ι→Set (Vec n)) (pr : ∀i,ClosedPrime (Y i)) (low : ∀i,AtLeast (Y i) id d)
    (up : ∀i,¬AtLeast (Y i) id (d+1)) :
    ∃G : MvPolynomial (AllPlanes d n) ℂ, G≠0 ∧ (∀P,incEval (⋃i,Y i) P=0 ↔ G∣P) ∧
      ∀H : HBlocks (d+1) (n+1),eval (toCoeff H) G=0 ↔ ∃p∈projectiveLocus (⋃i,Y i),Through H p := by
  choose F prime gen hit using fun i=>prime_chow (Y i) (pr i) (low i) (up i)
  letI : NormalizationMonoid (MvPolynomial (AllPlanes d n) ℂ) := Classical.choice inferInstance
  letI : NormalizedGCDMonoid (MvPolynomial (AllPlanes d n) ℂ) := UniqueFactorizationMonoid.toNormalizedGCDMonoid _
  let G:=Finset.univ.lcm F
  have divprod : G∣∏i,F i := Finset.lcm_dvd fun i hi=>Finset.dvd_prod_of_mem F hi
  have nprod : ∏i,F i≠0 := Finset.prod_ne_zero_iff.mpr fun i _=>(prime i).ne_zero
  refine ⟨G,fun h=>nprod (zero_dvd_iff.mp (h ▸ divprod)),fun P=>?_,fun H=>?_⟩
  · rw [incEval_eq_zero]
    change _ ↔ Finset.univ.lcm F ∣ P
    simp only [Finset.lcm_dvd_iff,Finset.mem_univ,true_implies,←gen,incEval_eq_zero,mem_iUnion]
    constructor
    · exact fun h i y hy=>h y ⟨i,hy⟩
    · rintro h y ⟨i,hy⟩; exact h i y hy
  · rw [projective_union]; simp only [mem_iUnion]
    constructor
    · intro zero
      have z : eval (toCoeff H) (∏i,F i)=0 := zero_dvd_iff.mp (zero ▸ map_dvd (eval (toCoeff H)) divprod)
      rw [map_prod,Finset.prod_eq_zero_iff] at z
      obtain ⟨i,_,zi⟩:=z
      obtain ⟨p,mem,through⟩:=(hit i H).mp zi
      exact ⟨p,⟨i,mem⟩,through⟩
    · rintro ⟨p,⟨i,mem⟩,through⟩
      have z:eval (toCoeff H) (F i)=0 := (hit i H).mpr ⟨p,mem,through⟩
      exact zero_dvd_iff.mp (z ▸ map_dvd (eval (toCoeff H)) (Finset.dvd_lcm (f:=F) (Finset.mem_univ i)))
end EAC.ResultI.Return14
end
