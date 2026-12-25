module
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Algebra.Group.IsCommutative
public import Mathlib.Algebra.Group.TypeTags.Hom
public import Mathlib.Algebra.Group.Hom.End
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Group

/-!
Robinson, A Course in the Theory of Groups, 2nd ed., Theorem 12.3.6,
p. 373 (cited in Invariants and Universality, p. 302). In Mathlib's
left-conjugation convention the endomorphism is D y a = [y,a].
Composition therefore reverses the order of the printed right actions.
-/
@[expose] public section
open scoped commutatorElement IsMulCommutative
universe u
namespace IU.Root.Ch17.JointGroups.Boundary.Levi
noncomputable section

variable {G : Type u} [Group G] (h : ∀ x y : G, ⁅⁅x, y⁆, y⁆ = 1)

include h

theorem comm_right (x y : G) : Commute ⁅x, y⁆ y :=
  commutatorElement_eq_one_iff_commute.mp (h x y)

theorem comm_left (x y : G) : Commute ⁅x, y⁆ x := by
  simpa only [commutatorElement_inv] using (comm_right h y x).inv_left

theorem inv_left (x y : G) : ⁅x⁻¹, y⁆ = ⁅y, x⁆ := by
  rw [commutatorElement_inv_left, mul_assoc, (comm_right h y x).eq, inv_mul_cancel_left]

theorem inv_right (x y : G) : ⁅x, y⁻¹⁆ = ⁅y, x⁆ := by
  rw [commutatorElement_inv_right, mul_assoc, (comm_left h y x).eq, inv_mul_cancel_left]

theorem self_conj (x y : G) : Commute x (y * x * y⁻¹) := by
  rw [← MulAut.conj_apply, conj_eq_commutatorElement_mul]
  exact (comm_right h y x).symm.mul_right (Commute.refl x)

/-- Robinson 12.3.6(i). Any two conjugates commute. -/
theorem normal_abelian (x : G) : IsMulCommutative (Subgroup.normalClosure {x}) := by
  apply Subgroup.isMulCommutative_closure
  intro a ha b hb _
  obtain ⟨a', ha', hca⟩ := Group.mem_conjugatesOfSet_iff.mp ha
  obtain ⟨b', hb', hcb⟩ := Group.mem_conjugatesOfSet_iff.mp hb
  obtain rfl : a' = x := ha'
  obtain rfl : b' = a' := hb'
  obtain ⟨y, rfl⟩ := isConj_iff.mp hca
  obtain ⟨z, rfl⟩ := isConj_iff.mp hcb
  have e := congrArg (MulAut.conj y) (self_conj h b' (y⁻¹ * z)).eq
  rw [map_mul _ b' _, map_mul _ _ b'] at e
  have t : MulAut.conj y ((y⁻¹ * z) * b' * (y⁻¹ * z)⁻¹) = z * b' * z⁻¹ := by
    rw [MulAut.conj_apply]
    group
  rw [t] at e
  exact e

omit h

variable (A : Subgroup G) [A.Normal] [IsMulCommutative A]

def act (y : G) : AddMonoid.End (Additive A) :=
  (((MulAut.conj y).toMonoidHom.comp A.subtype).codRestrict A
    (fun a => Subgroup.Normal.conj_mem (inferInstance : A.Normal) a.val a.property y)).toAdditive

def D (y : G) : AddMonoid.End (Additive A) := act A y - 1

def val (a : Additive A) : G := a.toMul.val

omit [A.Normal] [IsMulCommutative A] in
theorem val_injective : Function.Injective (val A) :=
  fun _ _ he => Additive.toMul.injective (Subtype.ext he)

theorem val_D (y : G) (a : Additive A) : val A (D A y a) = ⁅y, val A a⁆ := by
  change y * val A a * y⁻¹ / val A a = _
  rw [div_eq_mul_inv, commutatorElement_def]

omit [A.Normal] [IsMulCommutative A] in
theorem val_neg (a : Additive A) : val A (-a) = (val A a)⁻¹ := rfl

omit [A.Normal] [IsMulCommutative A] in
theorem val_zero : val A 0 = 1 := rfl

/-- Robinson (3), with endomorphisms composed on the left. -/
theorem D_mul (y z : G) : D A (y * z) = D A y + D A z + D A y * D A z := by
  have hact : act A (y * z) = act A y * act A z := by
    apply AddMonoidHom.ext
    intro a
    apply val_injective A
    change y * z * val A a * (y * z)⁻¹ = y * (z * val A a * z⁻¹) * y⁻¹
    group
  unfold D
  rw [hact, sub_mul, mul_sub, one_mul, mul_one]
  abel

include h

theorem D_sq (y : G) : D A y * D A y = 0 := by
  apply AddMonoidHom.ext
  intro a
  apply val_injective A
  change val A (D A y (D A y a)) = val A 0
  rw [val_D, val_D, val_zero]
  exact commutatorElement_eq_one_iff_commute.mpr (comm_left h y _).symm

/-- Robinson (4). -/
theorem D_inv (y : G) : D A y⁻¹ = -D A y := by
  apply AddMonoidHom.ext
  intro a
  apply val_injective A
  change val A (D A y⁻¹ a) = val A (-(D A y a))
  rw [val_D, val_neg, val_D, inv_left h, commutatorElement_inv]

#print axioms normal_abelian
#print axioms D_sq
#print axioms D_mul
#print axioms D_inv
end
end IU.Root.Ch17.JointGroups.Boundary.Levi
