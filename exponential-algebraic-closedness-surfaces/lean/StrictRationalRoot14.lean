module
public import StrictComplexPlaces14
@[expose] public section
noncomputable section
open Set Polynomial Algebra
open scoped Classical
namespace EAC.ResultI.Return14
variable {K Ω J : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]

/-- Characteristic-zero rationality of any singleton basic constructible subset of the affine line.
A nonzero inequation cannot be used to distinguish conjugates of an irreducible polynomial. -/
theorem unique_root_rational (g : J→K[X]) (f : K[X]) (z : Ω)
    (van : ∀j,aeval z (g j)=0) (good : aeval z f≠0)
    (unique : ∀w:Ω, (∀j,aeval w (g j)=0)→aeval w f≠0→w=z) :
    ∃c:K,algebraMap K Ω c=z := by
  letI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have alg : IsAlgebraic K z := by
    by_contra na
    have all (j:J) : g j=0 := by_contra fun nz=>na ⟨g j,nz,van j⟩
    have eq : (f.map (algebraMap K Ω))*(X-C z)=0 := by
      apply Polynomial.funext
      intro w
      simp only [eval_mul,eval_sub,eval_X,eval_C,eval_zero,eval_map_algebraMap]
      by_cases e : aeval w f=0
      · rw [e,zero_mul]
      · rw [unique w (fun j=>by rw [all,map_zero]) e,sub_self,mul_zero]
    have fn : f.map (algebraMap K Ω)≠0 := map_ne_zero (fun no=>good (no ▸ map_zero _))
    exact (mul_ne_zero fn (X_sub_C_ne_zero z)) eq
  have integral:=alg.isIntegral
  let m:=minpoly K z
  have other {w : Ω} (h : aeval w m=0) : w=z := by
    have same : m=minpoly K w:=minpoly.eq_of_irreducible_of_monic (minpoly.irreducible integral) h (minpoly.monic integral)
    apply unique
    · intro j; rw [←minpoly.dvd_iff,←same]; exact minpoly.dvd K z (van j)
    · intro bad; apply good; rw [←minpoly.dvd_iff,show minpoly K z=m from rfl,same]; exact minpoly.dvd K w bad
  have one : m.natDegree≤1 := by
    rw [←card_rootSet_eq_natDegree (K:=Ω) ((minpoly.irreducible integral).separable) (IsAlgClosed.splits (m.map (algebraMap K Ω)))]
    apply Fintype.card_le_one_iff.mpr
    intro x y
    apply Subtype.ext
    exact (other ((mem_rootSet_of_ne (minpoly.ne_zero integral)).mp x.property)).trans
      (other ((mem_rootSet_of_ne (minpoly.ne_zero integral)).mp y.property)).symm
  exact minpoly.natDegree_eq_one_iff.mp (le_antisymm one (minpoly.natDegree_pos integral))
end EAC.ResultI.Return14
end
