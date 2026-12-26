import ModCenter1639
import Coordinates1639

/-! Charts of constant coordinates in the Boolean quotient by the local centre. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
open scoped commutatorElement
open EastonBV EastonBV.Name IU1632
namespace IU1639.NamedGroup.Middle
universe u
variable {κ : Cardinal.{u}} {B : Type u} [CompleteBooleanAlgebra B] {p q r : B}
variable {C : Type u} [CommGroup C] {G H : Type u} [Group G] [Group H]
    {m n : ℕ}
variable {T : Canvas κ B C} {D : EqValue B G} {hg : ClassTwo G}
    {K : Fiber κ B} {x y : G} {a b : SmallDivisible κ}

namespace Projection
variable (U : Projection T D hg)

def value (p : B) (x : G) (a : SmallDivisible κ) :=
  p ≤ T.D.eq (U.π x) (T.ct (Multiplicative.ofAdd a))

theorem respects (h : p ≤ D.eq x y) : p ≤ T.D.eq (U.π x) (U.π y) := by
  rw [U.test]
  exact le_iInf fun z => commEq h (same D z)

theorem center (z : Subgroup.center G) : U.value p z.val 0 := by
  change p ≤ T.D.eq (U.π z.val) (T.ct 1)
  rw [map_one,← U.π.map_one,U.test]
  refine le_iInf fun a => ?_
  rw [commutatorElement_eq_one_iff_mul_comm.mpr
    (Subgroup.mem_center_iff.mp z.property a).symm,commutatorElement_eq_one_iff_mul_comm.mpr (one_mul a |>.trans (mul_one a).symm)]
  exact same _ _

variable {U}
theorem value.mono (h : U.value p x a) (he : q ≤ p) : U.value q x a :=
  he.trans h

theorem value.change (h : U.value p x a) (he : p ≤ D.eq y x) : U.value p y a :=
  joinEq (U.respects he) h

theorem value.unique (h : U.value p x a) (k : U.value p x b) (hp : ⊥ < p) : a = b :=
  Multiplicative.ofAdd.injective (T.read hp _ _ (joinEq (flipEq h) k))

theorem value.mul (h : U.value p x a) (k : U.value p y b) : U.value p (x*y) (a+b) := by
  unfold value
  rw [map_mul,ofAdd_add,map_mul]
  exact mulEq h k

theorem value.inv (h : U.value p x a) : U.value p x⁻¹ (-a) := by
  unfold value
  rw [map_inv,ofAdd_neg,map_inv]
  exact invEq h

theorem value.zpow (h : U.value p x a) (k : ℤ) : U.value p (x^k) (k • a) := by
  unfold value at *
  rw [map_zpow,ofAdd_zsmul,map_zpow,← project_eq,map_zpow,map_zpow,(project_eq p T.D _ _).mpr h]

theorem value.pow (h : U.value p x a) (k : ℕ) : U.value p (x^k) (k • a) := by
  simpa only [zpow_natCast,natCast_zsmul] using h.zpow (k : ℤ)

variable (U)
def chart (p : B) : AddSubgroup (SmallDivisible κ) where
  carrier := {a | ∃ x, U.value p x a}
  zero_mem' := ⟨_,U.center 1⟩
  add_mem' := by
    rintro _ _ ⟨x,hx⟩ ⟨y,hy⟩
    exact ⟨_,hx.mul hy⟩
  neg_mem' := by
    rintro _ ⟨x,hx⟩
    exact ⟨_,hx.inv⟩

theorem anti : Antitone U.chart := by
  rintro _ _ h _ ⟨x,hx⟩
  exact ⟨x,hx.mono h⟩

theorem enters (x : G) (hp : ⊥ < p) : ∃ q, ⊥ < q ∧ q ≤ p ∧
    ∃ a, U.value q x a ∧ ∃ N : ℕ, ∀ l ≥ N, a ∈ level U.chart l.factorial q := by
  obtain ⟨q,hq,hqp,a,ha⟩ := T.localize (U.π x) _ hp
  obtain ⟨N,hN⟩ := smallDivisible_clears a.toAdd
  refine ⟨q,hq,hqp,a.toAdd,ha,N,fun l hl => level_mem.mpr ⟨⟨x,ha⟩,?_⟩⟩
  obtain ⟨k,hk⟩ := Nat.factorial_dvd_factorial hl
  rw [hk,mul_comm,mul_smul]
  exact AddSubgroup.nsmul_mem _ hN _

end Projection

end IU1639.NamedGroup.Middle
