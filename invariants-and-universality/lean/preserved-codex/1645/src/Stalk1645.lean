import Ambient1645

/-! Quotient the globally typed sections of a group name by equality in
an ultrafilter. Only finite meets in the filter enter the group laws. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1645
open Cardinal IU1631 IU1632
open scoped Classical
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {a : Cardinal.{u}}
variable {G : GroupName B a}

def sectionSetoid (G : GroupName B a) (U : Ultra B) : Setoid {x // G.has ⊤ x} where
  r x y := U.holds (x.val.agree y.val)
  iseqv := {
    refl := fun x => (Index.agree_self x.val).symm ▸ U.top
    symm := fun {x y} h => U.up (Index.agree_symm x.val y.val).le h
    trans := fun {x y z} h k => U.up (Index.agree_trans x.val y.val z.val) (U.meet h k)
  }

def Stalk (_h : G.Laws ⊤) (U : Ultra B) : Type u := Quotient (sectionSetoid G U)

namespace Stalk
variable (h : G.Laws ⊤) (U : Ultra B)
abbrev Sec (G : GroupName B a) := {x // G.has ⊤ x}

def mk (x : Sec G) : Stalk h U := Quotient.mk (sectionSetoid G U) x

theorem sound (x y : Sec G) (he : ⊤ ≤ x.val.agree y.val) : mk h U x = mk h U y :=
  Quotient.sound (s := sectionSetoid G U) (U.up he U.top)

def smul (x y : Sec G) : Sec G :=
  ⟨G.mul x.val y.val, h.mul_mem ⊤ le_rfl _ _ x.property y.property⟩

def sinv (x : Sec G) : Sec G :=
  ⟨G.inv x.val, h.inv_mem ⊤ le_rfl _ x.property⟩

instance instMul : Mul (Stalk h U) where
  mul := Quotient.map₂ (smul h) fun x z h₁ y t h₂ =>
    U.up (h.mul_congr _ le_top x.val y.val z.val t.val
      (le_top.trans x.property) (le_top.trans y.property) inf_le_left inf_le_right)
      (U.meet h₁ h₂)

instance instInv : Inv (Stalk h U) where
  inv := Quotient.map (sinv h) fun x y hxy =>
    U.up (h.inv_congr _ le_top x.val y.val (le_top.trans x.property) le_rfl) hxy

instance instOne : One (Stalk h U) := ⟨mk h U ⟨G.unit, h.unit_mem⟩⟩

instance group : Group (Stalk h U) where
  one_mul x := Quotient.inductionOn x fun a =>
    sound h U (smul h ⟨G.unit,h.unit_mem⟩ a) a (h.left ⊤ le_rfl _ a.property)
  mul_one x := Quotient.inductionOn x fun a =>
    sound h U (smul h a ⟨G.unit,h.unit_mem⟩) a (h.right ⊤ le_rfl _ a.property)
  inv_mul_cancel x := Quotient.inductionOn x fun a =>
    sound h U (smul h (sinv h a) a) ⟨G.unit,h.unit_mem⟩ (h.inverse ⊤ le_rfl _ a.property)
  mul_assoc x y z := Quotient.inductionOn₃ x y z fun a b c =>
    sound h U (smul h (smul h a b) c) (smul h a (smul h b c))
      (h.assoc ⊤ le_rfl _ _ _ a.property b.property c.property)

@[instance_reducible] def commGroup (ha : G.abelian ⊤) (U : Ultra B) : CommGroup (Stalk ha.1 U) where
  mul_comm x y := Quotient.inductionOn₂ x y fun a b =>
    sound ha.1 U (smul ha.1 a b) (smul ha.1 b a) (ha.2 ⊤ le_rfl _ _ a.property b.property)

/-- Total extension off the domain by the identity element. -/
def map (x : Val B a) : Stalk h U := if hx : G.has ⊤ x then mk h U ⟨x,hx⟩ else 1

variable {x y : Val B a}

theorem map_of (hx : G.has ⊤ x) : map h U x = mk h U ⟨x,hx⟩ := dite_eq_left hx

theorem map_unit : map h U G.unit = 1 := map_of h U h.unit_mem

theorem map_eq (hx : G.has ⊤ x) (hy : G.has ⊤ y) :
    U.holds (x.agree y) ↔ map h U x = map h U y := by
  rw [map_of h U hx, map_of h U hy]
  exact ⟨fun t => Quotient.sound (s := sectionSetoid G U) t,
    fun t => Quotient.exact (s := sectionSetoid G U) t⟩

theorem map_mul (hx : G.has ⊤ x) (hy : G.has ⊤ y) :
    map h U (G.mul x y) = map h U x * map h U y := by
  rw [map_of h U (h.mul_mem ⊤ le_rfl _ _ hx hy), map_of h U hx, map_of h U hy]
  rfl

theorem map_inv (hx : G.has ⊤ x) : map h U (G.inv x) = (map h U x)⁻¹ := by
  rw [map_of h U (h.inv_mem ⊤ le_rfl _ hx), map_of h U hx]
  rfl

theorem exists_rep (z : Stalk h U) : ∃ x, G.has ⊤ x ∧ map h U x = z :=
  Quotient.inductionOn z fun x => ⟨x.val,x.property,map_of h U x.property⟩

theorem sectionMap : SectionMap U G (map h U) :=
  ⟨map_unit h U,fun _ _ => map_eq h U,fun _ _ => map_mul h U⟩
end Stalk
end IU1645
end

#print axioms IU1645.Stalk.group
#print axioms IU1645.Stalk.commGroup
#print axioms IU1645.Stalk.sectionMap
#print axioms IU1645.Stalk.exists_rep
