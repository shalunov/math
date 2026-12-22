module
public import StrictConstructibleImages14
public import StrictRationalRoot14
@[expose] public section
noncomputable section
open Set Algebra Polynomial PrimeSpectrum
open scoped Classical
namespace EAC.ResultI.Return14
variable {R : Type} [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]

def rowHolds {E : Type} [CommRing E] (C : BasicConstructibleSetData R[X]) (η : R→+*E) (w:E) :=
  C.f.eval₂ η w≠0 ∧ ∀j,(C.g j).eval₂ η w=0

/-- A scalar polynomial cell that is single-valued at every complex point cannot separate
two values over any extension, even with transcendental base coordinates. -/
theorem row_function_basechange (C : BasicConstructibleSetData R[X])
    (func : ∀τ:R→ₐ[ℂ]ℂ,∀z w:ℂ,rowHolds C τ.toRingHom z → rowHolds C τ.toRingHom w→z=w)
    {E : Type} [Field E] [Algebra ℂ E] [Algebra R E] [IsScalarTower ℂ R E]
    (z w:E) (hz : rowHolds C (algebraMap R E) z) (hw : rowHolds C (algebraMap R E) w) : z=w := by
  by_contra neq
  let A:=Algebra.adjoin R ({z,w}:Set E)
  have fg : A.FG := ⟨{z,w},by simp [A]⟩
  letI : Algebra.FiniteType R A:=A.fg_iff_finiteType.mp fg
  letI : Algebra.FiniteType ℂ A:=Algebra.FiniteType.trans (S:=R) (by infer_instance) (by infer_instance)
  let x : A := ⟨z,Algebra.subset_adjoin (by simp)⟩
  let y : A := ⟨w,Algebra.subset_adjoin (by simp)⟩
  let ev (p : R[X]) (u:A):=p.eval₂ (algebraMap R A) u
  have comp : A.val.toRingHom.comp (algebraMap R A)=algebraMap R E := RingHom.ext (fun r=>A.val.commutes r)
  have inc (p : R[X]) (u:A) : (ev p u : E)=p.eval₂ (algebraMap R E) (u:E) := by
    change A.val.toRingHom (p.eval₂ (algebraMap R A) u)=p.eval₂ (algebraMap R E) (A.val.toRingHom u)
    rw [Polynomial.hom_eval₂,comp]
  have nzx : ev C.f x≠0 := fun e=>hz.1 ((inc _ _).symm.trans (congrArg Subtype.val e))
  have nzy : ev C.f y≠0 := fun e=>hw.1 ((inc _ _).symm.trans (congrArg Subtype.val e))
  have diff : x-y≠0 := sub_ne_zero.mpr (fun eq=>neq (congrArg Subtype.val eq))
  obtain ⟨ρ,nρ⟩:=affine_nonzero_place A (ev C.f x * ev C.f y * (x-y)) (mul_ne_zero (mul_ne_zero nzx nzy) diff)
  let τ:=ρ.comp (IsScalarTower.toAlgHom ℂ R A)
  have comm (p : R[X]) (u:A) : ρ (ev p u)=p.eval₂ τ.toRingHom (ρ u) :=
    Polynomial.hom_eval₂ _ _ _ _
  rw [map_mul,map_mul,map_sub] at nρ
  have tr (u:A) (h : rowHolds C (algebraMap R E) (u:E)) (live : ρ (ev C.f u)≠0) :
      rowHolds C τ.toRingHom (ρ u) := by
    refine ⟨comm C.f u ▸ live,fun j=>?_⟩
    rw [←comm]
    exact (congrArg ρ (show ev (C.g j) u=0 from Subtype.ext ((inc _ _).trans (h.2 _)))).trans (map_zero _)
  exact ((mul_ne_zero_iff.mp nρ).2) (sub_eq_zero.mpr (func τ _ _
    (tr x hz (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp nρ).1).1)
    (tr y hw (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp nρ).1).2)))
end EAC.ResultI.Return14
end
