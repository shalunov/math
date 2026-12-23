module
public import JointGroupsCircleTorsionExact
public import Mathlib.Algebra.EuclideanDomain.Int

@[expose] public section
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

theorem coprime_killed_split {A : Type u} [AddCommGroup A] {m n : ℕ}
    (hmn : Nat.Coprime m n) (h : ∀ x : A, (m*n : ℕ) • x = 0) :
    Nonempty ((killedBy A m × killedBy A n) ≃+ A) := by
  let a := Int.gcdA (m : ℤ) (n : ℤ)
  let b := Int.gcdB (m : ℤ) (n : ℤ)
  have hab : a * (m : ℤ) + b * (n : ℤ) = 1 := by
    simpa [a,b,mul_comm,Int.gcd_natCast_natCast,hmn.gcd_eq_one] using
      (Int.gcd_eq_gcd_ab (m : ℤ) (n : ℤ)).symm
  have htotal (x : A) : b • (n • x) + a • (m • x) = x := by
    rw [← natCast_zsmul,← natCast_zsmul,smul_smul,smul_smul,← add_zsmul,add_comm,hab,one_zsmul]
  let project (x : A) : killedBy A m × killedBy A n :=
    (⟨b • (n • x),mem_killedBy.mpr (by
      rw [← natCast_zsmul,← natCast_zsmul,smul_comm (m : ℤ) b,smul_smul (m : ℤ) (n : ℤ),
        ← Nat.cast_mul, natCast_zsmul,h,smul_zero])⟩,
    ⟨a • (m • x),mem_killedBy.mpr (by
      rw [← natCast_zsmul,← natCast_zsmul,smul_comm (n : ℤ) a,smul_smul (n : ℤ) (m : ℤ),
        ← Nat.cast_mul,mul_comm n m,natCast_zsmul,h,smul_zero])⟩)
  refine ⟨{
    toFun := fun x => x.1.val+x.2.val
    invFun := project
    map_add' := by
      rintro ⟨x,y⟩ ⟨z,w⟩
      change x.val + z.val + (y.val + w.val) = x.val + y.val + (z.val + w.val)
      exact add_add_add_comm _ _ _ _
    left_inv := ?_
    right_inv := htotal }⟩
  rintro ⟨x,y⟩
  have hx := mem_killedBy.mp x.property
  have hy := mem_killedBy.mp y.property
  apply Prod.ext
  · apply Subtype.ext
    change b • (n • (x.val+y.val)) = x.val
    rw [nsmul_add,hy,add_zero]
    simpa only [hx,smul_zero,add_zero] using htotal x.val
  · apply Subtype.ext
    change a • (m • (x.val+y.val)) = y.val
    rw [nsmul_add,hx,zero_add]
    simpa only [hy,smul_zero,zero_add] using htotal y.val

#print axioms coprime_killed_split
end
end IU.Root.Ch17.JointGroups
