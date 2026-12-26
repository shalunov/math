import IU845Order
import Mathlib.RingTheory.Localization.Defs
namespace IU845
universe u
variable {M : Type u} [L.Structure M]
noncomputable section
def positiveDen (b : Base M) : Submonoid (N b) where
  carrier := {x : N b | 0 < x}
  one_mem' := (zero_lt_one : (0 : N b) < 1)
  mul_mem' := fun {_ _} h k => N.posMul h k
abbrev Den (b : Base M) := ↥(positiveDen b)
abbrev Fr (b : Base M) := Localization (positiveDen b)
namespace Fr
open Localization
variable {b : Base M}
theorem pos (d : Den b) : 0 < d.val := d.property

theorem eq {a c : N b} {d e : Den b} : mk a d = mk c e ↔ a*e.val = c*d.val := by
  rw [mk_eq_mk_iff,r_iff_exists]
  constructor
  · rintro ⟨v,h⟩
    change v.val * (e.val*a) = v.val*(d.val*c) at h
    rw [mul_comm a,mul_comm c]
    exact mul_left_cancel₀ (pos v).ne' h
  · intro h
    refine ⟨1,?_⟩
    change (1:N b)*(e.val*a) = 1*(d.val*c)
    rw [mul_comm e.val,h,mul_comm c]

theorem inc (a : N b) (d f : Den b) :
    mk a d = mk (a*f.val) (d*f) := by
  apply eq.mpr
  change a*(d.val*f.val) = _
  ring

theorem common {P : Fr b → Fr b → Prop}
    (h : ∀ (x y : N b) (d : Den b), P (mk x d) (mk y d)) (x y : Fr b) : P x y := by
  refine Localization.induction_on₂ x y ?_
  rintro ⟨a,d⟩ ⟨c,e⟩
  rw [inc a d e,inc c e d,mul_comm e d]
  apply h

theorem common3 {P : Fr b → Fr b → Fr b → Prop}
    (h : ∀ (x y z : N b) (d : Den b), P (mk x d) (mk y d) (mk z d))
    (x y z : Fr b) : P x y z := by
  revert x y
  refine common (fun a c d => ?_)
  refine Localization.induction_on z ?_
  rintro ⟨v,e⟩
  rw [inc a d e,inc c d e,inc v e d,mul_comm e d]
  apply h

theorem injective (d : Den b) : Function.Injective (fun x => mk x d) :=
  fun _ _ h => mul_right_cancel₀ (pos d).ne' (eq.mp h)

instance : LE (Fr b) := ⟨fun x y => ∃ z, x + z = y⟩
theorem same {a c : N b} {d : Den b} : mk a d ≤ mk c d ↔ a ≤ c := by
  constructor
  · rintro ⟨z,h⟩
    revert h
    refine Localization.induction_on z ?_
    rintro ⟨v,e⟩ h
    rw [add_mk,inc c d e] at h
    have l := N.leAdd (e.val*a) (d.val*v)
    rw [add_comm,injective _ h] at l
    rw [mul_comm c] at l
    exact le_of_not_gt (fun g => (N.mulLt g (pos e)).not_ge l)
  · intro h
    obtain ⟨k,hk⟩ := N.existsAdd a c h
    exact ⟨mk k d,by rw [add_mk_self,← hk]⟩

instance : LinearOrder (Fr b) where
  le_refl x := ⟨0,add_zero x⟩
  le_trans := by
    rintro x y z ⟨u,rfl⟩ ⟨v,rfl⟩
    exact ⟨u+v,(add_assoc _ _ _).symm⟩
  le_antisymm := common (fun _ _ _ e t =>
    congrArg (fun a => mk a _) (le_antisymm (same.mp e) (same.mp t)))
  le_total := common (fun a c _ => (le_total a c).imp same.mpr same.mpr)
  toDecidableLE := Classical.decRel _

theorem le {a c : N b} {d e : Den b} : mk a d ≤ mk c e ↔ a*e.val ≤ c*d.val := by
  rw [inc a d e,inc c e d,mul_comm e d,same]
theorem lt {a c : N b} {d e : Den b} : mk a d < mk c e ↔ a*e.val < c*d.val := by
  rw [lt_iff_le_not_ge,le,le,← lt_iff_le_not_ge]
theorem nn (x : Fr b) : 0 ≤ x := ⟨x,zero_add _⟩
theorem mp {a : N b} {d : Den b} : 0 < mk a d ↔ 0 < a := by
  rw [← mk_zero d,lt_iff_le_not_ge,same,same,← lt_iff_le_not_ge]

instance : ExistsAddOfLE (Fr b) := ⟨fun ⟨x,h⟩ => ⟨x,h.symm⟩⟩
instance : IsOrderedCancelAddMonoid (Fr b) where
  add_le_add_left := by
    rintro a c ⟨v,rfl⟩ d
    exact ⟨v,by rw [add_right_comm]⟩
  le_of_add_le_add_left := common3 (fun a c d e h => by
    rw [add_mk_self,add_mk_self,same] at h
    exact same.mpr (le_of_add_le_add_left h))

theorem mulPos {x y : Fr b} (h : 0 < x) (g : 0 < y) : 0 < x*y := by
  revert h g
  refine Localization.induction_on₂ x y ?_
  rintro ⟨a,d⟩ ⟨c,e⟩ h g
  rw [mk_mul]
  exact mp.mpr (N.posMul (mp.mp h) (mp.mp g))

theorem mult {a x y : Fr b} (h : 0 < a) (l : x < y) : a*x < a*y := by
  obtain ⟨d,e⟩ := exists_add_of_le l.le
  have p := (nn d).lt_of_ne (fun u => l.ne (by rw [e,← u,add_zero]))
  rw [e,mul_add]
  exact lt_add_of_pos_right _ (mulPos h p)

theorem onePos : 0 < (1 : Fr b) := by
  rw [← mk_one (S := positiveDen b)]
  exact mp.mpr zero_lt_one

instance : IsStrictOrderedRing (Fr b) where
  zero_le_one := nn _
  exists_pair_ne := ⟨0,1,onePos.ne⟩
  mul_lt_mul_of_pos_left _ p _ _ h := mult p h
  mul_lt_mul_of_pos_right a p _ _ h := by rw [mul_comm _ a,mul_comm _ a]; exact mult p h

theorem quotient {y : Fr b} (p : 0 < y) (x : Fr b) : ∃ v, v * y = x := by
  revert p
  refine Localization.induction_on y ?_
  rintro ⟨a,d⟩ h
  let e : Den b := ⟨a,mp.mp h⟩
  refine ⟨x * mk d.val e,?_⟩
  rw [mul_assoc,mk_mul,show mk (d.val*a) (e*d) = 1 by
    rw [← mk_one (S := positiveDen b),eq]
    change (d.val*a)*1 = 1*(a*d.val)
    ring,mul_one]

theorem mid {x y : Fr b} (l : x < y) : ∃ z, x < z ∧ z < y := by
  obtain ⟨v,e⟩ := quotient (add_pos onePos onePos) (x+y)
  rw [mul_add,mul_one] at e
  refine ⟨v,lt_of_not_ge ?_,lt_of_not_ge ?_⟩
  · exact fun h => (add_lt_add_of_le_of_lt h (lt_of_le_of_lt h l)).ne e
  · exact fun h => (add_lt_add_of_lt_of_le (lt_of_lt_of_le l h) h).ne e.symm
end Fr
end
end IU845
