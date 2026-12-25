import Mathlib.SetTheory.Cardinal.Arithmetic

universe u v
open Cardinal
open scoped Classical
namespace Width

/-- Only a finite union is needed, even at a singular cardinal. -/
theorem small_blocks {I : Type u} [Infinite I] {J B : Type v} {b : J → B}
    (small : ∀ i, lift.{u} #{j | b j = i} < lift.{v} #I) (T : Finset B) :
    lift.{u} #{j | b j ∈ T} < lift.{v} #I := by
  have inf : ℵ₀ ≤ lift.{v} #I := aleph0_le_lift.mpr (aleph0_le_mk I)
  induction T using Finset.induction_on with
  | empty => simpa using aleph0_pos.trans_le inf
  | @insert a T _ ih =>
    have e : {j | b j ∈ insert a T} = {j | b j = a} ∪ {j | b j ∈ T} := by
      ext
      simp
    rw [e]
    apply lt_of_le_of_lt (lift_le.mpr (mk_union_le _ _))
    rw [lift_add]
    exact add_lt_of_lt inf (small a) ih

end Width
