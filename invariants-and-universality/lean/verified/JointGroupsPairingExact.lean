module
public import JointGroupsRootInvarianceExact
public import Mathlib.Tactic.Abel

@[expose] public section
open scoped commutatorElement
universe u v w
namespace IU.Root.Ch17.JointGroups
variable {A : Type u} {B : Type v} {D : Type w} [AddCommGroup A] [AddCommGroup B] [AddCommGroup D]

/-- The tensor-pairing group of the book, equation (uni:heis). -/
structure PairingGroup (t : A →+ B →+ D) where
  left : A
  right : B
  center : D

namespace PairingGroup
variable {t : A →+ B →+ D}

@[ext] theorem extensionality {x y : PairingGroup t}
    (hl : x.left = y.left) (hr : x.right = y.right) (hz : x.center = y.center) :
    x = y := by cases x; cases y; congr

instance : Group (PairingGroup t) where
  mul x y := ⟨x.left + y.left, x.right + y.right, x.center + y.center + t x.left y.right⟩
  one := ⟨0,0,0⟩
  inv x := ⟨-x.left,-x.right,-x.center + t x.left x.right⟩
  mul_assoc x y z := by
    apply extensionality
    · exact add_assoc ..
    · exact add_assoc ..
    · change (x.center + y.center + t x.left y.right) + z.center + t (x.left + y.left) z.right =
        x.center + (y.center + z.center + t y.left z.right) + t x.left (y.right + z.right)
      simp only [map_add,AddMonoidHom.add_apply]
      abel
  one_mul x := by
    apply extensionality
    · exact zero_add _
    · exact zero_add _
    · change 0 + x.center + t 0 x.right = x.center
      simp
  mul_one x := by
    apply extensionality
    · exact add_zero _
    · exact add_zero _
    · change x.center + 0 + t x.left 0 = x.center
      simp
  inv_mul_cancel x := by
    apply extensionality
    · exact neg_add_cancel _
    · exact neg_add_cancel _
    · change (-x.center + t x.left x.right) + x.center + t (-x.left) x.right = 0
      simp only [map_neg,AddMonoidHom.neg_apply]
      abel

@[simp] theorem mul_left (x y : PairingGroup t) : (x * y).left = x.left + y.left := rfl
@[simp] theorem mul_right (x y : PairingGroup t) : (x * y).right = x.right + y.right := rfl
@[simp] theorem mul_center (x y : PairingGroup t) :
    (x * y).center = x.center + y.center + t x.left y.right := rfl
@[simp] theorem inv_left (x : PairingGroup t) : x⁻¹.left = -x.left := rfl
@[simp] theorem inv_right (x : PairingGroup t) : x⁻¹.right = -x.right := rfl
@[simp] theorem inv_center (x : PairingGroup t) : x⁻¹.center = -x.center + t x.left x.right := rfl

theorem commutator_coordinates (x y : PairingGroup t) :
    ⁅x,y⁆ = ⟨0,0,t x.left y.right - t y.left x.right⟩ := by
  rw [commutatorElement_def]
  apply extensionality
  · simp only [mul_left,inv_left]; abel
  · simp only [mul_right,inv_right]; abel
  · simp only [mul_center,mul_left,inv_center,inv_left,inv_right,map_add,
      AddMonoidHom.add_apply,map_neg,AddMonoidHom.neg_apply]
    abel

def centerEmbedding (t : A →+ B →+ D) : Multiplicative D →* PairingGroup t where
  toFun d := ⟨0,0,d.toAdd⟩
  map_one' := rfl
  map_mul' x y := by
    apply extensionality
    · exact (zero_add (0 : A)).symm
    · exact (zero_add (0 : B)).symm
    · change x.toAdd + y.toAdd = x.toAdd + y.toAdd + t 0 0
      simp

theorem centerEmbedding_injective : Function.Injective (centerEmbedding t) :=
  fun _ _ h => congrArg Multiplicative.ofAdd (congrArg center h)

theorem center_commutes (x : PairingGroup t) (d : Multiplicative D) :
    Commute x (centerEmbedding t d) := by
  apply extensionality <;> simp [centerEmbedding,add_comm]

theorem classTwo : ClassTwo (PairingGroup t) := by
  intro x y z
  rw [commutator_coordinates]
  exact center_commutes x (Multiplicative.ofAdd (t y.left z.right - t z.left y.right))

theorem commutator_le_centerEmbedding :
    commutator (PairingGroup t) ≤ (centerEmbedding t).range := by
  rw [commutator_eq_closure,Subgroup.closure_le]
  intro z hz
  obtain ⟨x,y,rfl⟩ := mem_commutatorSet_iff.mp hz
  exact ⟨Multiplicative.ofAdd (t x.left y.right - t y.left x.right), (commutator_coordinates x y).symm⟩

#print axioms commutator_coordinates
#print axioms commutator_le_centerEmbedding
end PairingGroup
end IU.Root.Ch17.JointGroups
