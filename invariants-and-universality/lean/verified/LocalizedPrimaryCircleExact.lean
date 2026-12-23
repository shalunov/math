module
public import CoherentPrimaryActionExact
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Tactic.Ring

@[expose] public section
open scoped Cardinal Classical
namespace IU.Root.Ch17.JointGroups
noncomputable section

/-- The rational subring `ℤ[1/p]`, using its exact denominator criterion. -/
def localizeNat (p : ℕ) : Subring ℚ where
  carrier := {q | ∃ (n : ℕ) (z : ℤ), q * (p : ℚ)^n = z}
  zero_mem' := ⟨0,0,by simp⟩
  one_mem' := ⟨0,1,by simp⟩
  add_mem' := by
    intro x y
    rintro ⟨a,z,hx⟩ ⟨b,w,hy⟩
    refine ⟨a+b,z*(p : ℤ)^b + w*(p : ℤ)^a,?_⟩
    push_cast
    rw [pow_add]
    calc
      (x+y) * ((p:ℚ)^a * (p:ℚ)^b) =
        (x * (p:ℚ)^a) * (p:ℚ)^b + (y * (p:ℚ)^b) * (p:ℚ)^a := by ring
      _ = _ := by rw [hx,hy]
  neg_mem' := by
    intro x
    rintro ⟨n,z,hx⟩
    exact ⟨n,-z,by rw [neg_mul,hx,Int.cast_neg]⟩
  mul_mem' := by
    intro x y
    rintro ⟨a,z,hx⟩ ⟨b,w,hy⟩
    refine ⟨a+b,z*w,?_⟩
    rw [Int.cast_mul,pow_add,← hx,← hy]
    ring

def primaryCircle (p : ℕ) : AddSubgroup (AddCircle (1:ℚ)) where
  carrier := {x | ∃ n : ℕ, p^n • x = 0}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro x y ⟨m,hm⟩ ⟨n,hn⟩
    refine ⟨max m n,?_⟩
    rw [nsmul_add,kills_at_later_depth (le_max_left m n) hm,
      kills_at_later_depth (le_max_right m n) hn,add_zero]
  neg_mem' := by
    intro x
    rintro ⟨n,hn⟩
    exact ⟨n,by rw [smul_neg,hn,neg_zero]⟩

theorem primaryCircle_primary (p : ℕ) : PrimaryGroup p (primaryCircle p) := by
  rintro ⟨x,⟨n,hn⟩⟩
  exact ⟨n,Subtype.ext hn⟩

def localizedResidue (p : ℕ) : localizeNat p →+ primaryCircle p where
  toFun q := ⟨(q.val : AddCircle (1:ℚ)),by
    obtain ⟨n,z,hz⟩ := q.property
    refine ⟨n,?_⟩
    rw [← AddCircle.coe_nsmul,AddCircle.coe_eq_zero_iff]
    refine ⟨z,?_⟩
    rw [zsmul_eq_mul,mul_one,nsmul_eq_mul,Nat.cast_pow,mul_comm,hz]⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def rootAt (p : ℕ) (hp : p ≠ 0) (n : ℕ) : localizeNat p :=
  ⟨1 / (p:ℚ)^n,⟨n,1,by
    rw [Int.cast_one,div_mul_cancel₀]
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hp)⟩⟩

theorem rootAt_eq_one (p : ℕ) (hp : p ≠ 0) (n : ℕ) :
    p^n • rootAt p hp n = 1 := by
  apply Subtype.ext
  change ((p^n) • (1 / (p:ℚ)^n)) = (1 : ℚ)
  rw [nsmul_eq_mul,Nat.cast_pow,mul_comm,div_mul_cancel₀]
  exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hp)

theorem rootAt_order (p : ℕ) (hp : p ≠ 0) (n : ℕ) :
    addOrderOf (localizedResidue p (rootAt p hp n)) = p^n := by
  rw [← addOrderOf_injective (primaryCircle p).subtype Subtype.coe_injective]
  change addOrderOf (↑(1 / (p:ℚ)^n) : AddCircle (1:ℚ)) = p^n
  simpa only [Nat.cast_one,Nat.cast_pow,mul_one] using
    (AddCircle.addOrderOf_div_of_gcd_eq_one (p:= (1:ℚ)) (m:=1) (n:=p^n)
      (pow_pos (Nat.pos_of_ne_zero hp) _) (Nat.gcd_one_left _))

theorem localizedResidue_surjective (p : ℕ) (hp : p ≠ 0) :
    Function.Surjective (localizedResidue p) := by
  rintro ⟨y,⟨n,hn⟩⟩
  obtain ⟨a,_,ha⟩ := (AddCircle.nsmul_eq_zero_iff (p:= (1:ℚ)) (pow_pos (Nat.pos_of_ne_zero hp) _)).mp hn
  refine ⟨a • rootAt p hp n,Subtype.ext ?_⟩
  change (↑(a • (1 / (p:ℚ)^n)) : AddCircle (1:ℚ)) = y
  change (↑((a:ℚ) / (↑(p^n):ℚ) * 1) : AddCircle (1:ℚ)) = y at ha
  rw [nsmul_eq_mul, ← mul_div_assoc, mul_one]
  simpa only [mul_one,Nat.cast_pow] using ha

#print axioms rootAt_order
#print axioms localizedResidue_surjective
end
end IU.Root.Ch17.JointGroups
