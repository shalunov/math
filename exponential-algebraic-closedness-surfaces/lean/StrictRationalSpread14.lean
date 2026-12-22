module
public import StrictFunctionTransfer14
@[expose] public section
noncomputable section
open Set Algebra Polynomial PrimeSpectrum
open scoped Classical
namespace EAC.ResultI.Return14
variable {R : Type} [CommRing R] [IsDomain R] [Algebra ℂ R]
def clearEval (P : R[X]) (a b : R) : R :=
  ∑i∈Finset.range (P.natDegree+1),P.coeff i * a^i * b^(P.natDegree-i)

theorem clear_eval {L : Type} [Field L] (τ : R→+*L) (P : R[X]) (a b : R) (hb : τ b≠0) :
    τ (clearEval P a b) = (τ b)^P.natDegree * P.eval₂ τ (τ a/τ b) := by
  rw [clearEval,map_sum,eval₂_eq_sum_range,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have le : i≤P.natDegree:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [map_mul,map_mul,map_pow,map_pow,div_pow]
  have ex : τ b ^ P.natDegree = τ b ^ (P.natDegree-i)*τ b ^ i := by rw [←pow_add,Nat.sub_add_cancel le]
  rw [ex]
  field_simp

/-- A valid point at the generic fraction field supplies a single honest rational formula
and a single nonempty base open on which all its original equations and guard hold. -/
theorem spread_row_fraction (D : BasicConstructibleSetData R[X]) (t : FractionRing R)
    (hit : rowHolds D (algebraMap R (FractionRing R)) t) :
    ∃a b h:R,h≠0 ∧ ∀τ:R→ₐ[ℂ]ℂ,τ h≠0 → τ b≠0 ∧ rowHolds D τ.toRingHom (τ a/τ b) := by
  let K:=FractionRing R
  let m:=algebraMap R K
  obtain ⟨a,b,hb,rep⟩:=IsFractionRing.div_surjective R t
  have nz : b≠0:=mem_nonZeroDivisors_iff_ne_zero.mp hb
  have mb : m b≠0 := fun h=>nz ((IsFractionRing.injective R K) (h.trans (map_zero _).symm))
  have cf : clearEval D.f a b≠0 := by
    intro zero
    have e:=clear_eval m D.f a b mb
    rw [zero,map_zero,rep] at e
    exact (mul_ne_zero (pow_ne_zero _ mb) hit.1) e.symm
  have cg (j : Fin D.n) : clearEval (D.g j) a b=0 := by
    apply IsFractionRing.injective R K
    rw [map_zero,clear_eval m (D.g j) a b mb,rep,hit.2, mul_zero]
  refine ⟨a,b,b*clearEval D.f a b,mul_ne_zero nz cf,fun τ live=>?_⟩
  rw [map_mul] at live
  have τb := (mul_ne_zero_iff.mp live).1
  have τf := (mul_ne_zero_iff.mp live).2
  refine ⟨τb,fun no=>τf ?_,fun j=>?_⟩
  · change τ.toRingHom (clearEval D.f a b)=0
    rw [clear_eval _ _ _ _ τb]
    exact mul_eq_zero_of_right _ no
  · have e:=clear_eval τ.toRingHom (D.g j) a b τb
    rw [cg,map_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero _ τb)
end EAC.ResultI.Return14
end
