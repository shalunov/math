module
public import Mathlib.SetTheory.Cardinal.Finsupp
public import Mathlib.GroupTheory.Divisible
public import Mathlib.Data.Rat.Encodable
public import Mathlib.Topology.Instances.AddCircle.Defs

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

abbrev RationalDivisibleAtom := ℚ × AddCircle (1 : ℚ)

abbrev SmallDivisible (b : Cardinal.{u}) := b.ord.ToType →₀ ULift.{u} RationalDivisibleAtom

instance finsupp_divisibleInt {α : Type u} {D : Type u} [AddCommGroup D] [DivisibleBy D ℤ] :
    DivisibleBy (α →₀ D) ℤ := divisibleByOfSMulRightSurj (α →₀ D) ℤ (fun {n} hn a => by
  classical
  let f (x : D) := if x = 0 then 0 else DivisibleBy.div x n
  have hf : f 0 = 0 := by simp [f]
  refine ⟨Finsupp.mapRange f hf a,?_⟩
  ext i
  change (n • Finsupp.mapRange f hf a) i = a i
  rw [Finsupp.smul_apply,Finsupp.mapRange_apply]
  by_cases hi : a i = 0
  · simp [f,hi]
  · simp [f,hi,DivisibleBy.div_cancel (a i) hn])

theorem rationalDivisibleAtom_countable : Countable RationalDivisibleAtom := by
  have : Countable (AddCircle (1:ℚ)) :=
    (QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℚ))).countable
  infer_instance

theorem smallDivisible_card {b : Cardinal.{u}} (hb : ℵ₀ ≤ b) :
    Cardinal.mk (SmallDivisible b) = b := by
  have : Infinite b.ord.ToType :=
    Cardinal.infinite_iff.mpr ((Cardinal.mk_ord_toType b).symm ▸ hb)
  have : Countable RationalDivisibleAtom := rationalDivisibleAtom_countable
  rw [Cardinal.mk_finsupp_of_infinite,Cardinal.mk_ord_toType]
  exact max_eq_left (Cardinal.mk_le_aleph0.trans hb)

def rationalOrderTag (n : ℕ) : RationalDivisibleAtom :=
  if n = 0 then (1,0) else (0,(↑(1 / (n:ℚ)) : AddCircle (1:ℚ)))

theorem rationalOrderTag_order (n : ℕ) : addOrderOf (rationalOrderTag n) = n := by
  by_cases h : n = 0
  · subst n
    apply addOrderOf_eq_zero_iff'.mpr
    intro k hk H
    have h₁ : (k : ℕ) • (1 : ℚ) = 0 := congrArg Prod.fst H
    simp [nsmul_eq_mul, Nat.ne_of_gt hk] at h₁
  · have h₀ : Fact (0 < (1 : ℚ)) := ⟨zero_lt_one⟩
    have hq : addOrderOf (↑(1 / (n:ℚ)) : AddCircle (1:ℚ)) = n := by
      simpa only [Nat.cast_one,mul_one] using
        (AddCircle.addOrderOf_div_of_gcd_eq_one (p:= (1:ℚ)) (m:=1)
          (Nat.pos_of_ne_zero h) (Nat.gcd_one_left n))
    rw [rationalOrderTag,ite_eq_right h]
    let e : AddCircle (1:ℚ) →+ RationalDivisibleAtom :=
      (0 : AddCircle (1:ℚ) →+ ℚ).prod (AddMonoidHom.id _)
    have he : Function.Injective e := fun x y h => congrArg Prod.snd h
    exact (addOrderOf_injective e he _).trans hq

#print axioms smallDivisible_card
#print axioms rationalOrderTag_order
end
end IU.Root.Ch17.JointGroups
