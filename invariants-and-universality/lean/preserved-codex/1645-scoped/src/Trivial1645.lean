import AlgebraAPI1645
import Test1645

/-! The singleton group and singleton tensor on a checked point.
    The carrier predicate uses Boolean equality with that point. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1645
open Cardinal IU1631
universe u
variable {B I : Type u} [CompleteBooleanAlgebra B] {a : Cardinal.{u}}

namespace SingletonName
variable (z : Val B a)

def group : GroupName B a where
  carrier := z.agree
  unit := z
  inv _ := z
  mul _ _ := z

theorem self (q : B) : q ≤ z.agree z := le_top.trans z.agree_self.ge

theorem laws (p : B) : (group z).Laws p where
  ext _ _ _ _ hx hxy := Test.trans hx hxy
  unit_mem := self z p
  inv_mem q _ _ _ := self z q
  mul_mem q _ _ _ _ _ := self z q
  inv_congr q _ _ _ _ _ := self z q
  mul_congr q _ _ _ _ _ _ _ _ _ := self z q
  assoc q _ _ _ _ _ _ _ := self z q
  left _ _ _ hx := hx
  right _ _ _ hx := hx
  inverse q _ _ _ := self z q

theorem abelian (p : B) : (group z).abelian p :=
  ⟨laws z p, fun q _ _ _ _ _ => self z q⟩

theorem exponent (p : B) (n : ℕ) : (group z).exponent p n := by
  intro q _ x _
  cases n <;> exact self z q

theorem holds (L : Law) (p : B) : L.holds p (group z) := by
  have htwo : (group z).classTwo p := fun q _ _ _ _ _ _ _ => self z q
  refine ⟨laws z p, ?_⟩
  cases L with
  | two => exact htwo
  | exponent e _ => exact ⟨htwo, exponent z p e⟩
  | derived n _ => exact ⟨htwo, fun q hq x hx => exponent z p n q hq x hx.1⟩
  | small _ =>
    refine ⟨?_, fun _ => exponent z p 4⟩
    intro q _ x _ hx _
    have h : q ≤ x.agree z := hx.1.trans_eq (z.agree_symm x)
    exact h.trans (le_sup_left.trans le_sup_left)

def tensor (I : Type u) : TensorName B I a where
  input _ := group z
  output := group z
  op _ := z

theorem tensor_laws (p : B) : (tensor z I).Laws p where
  inputs _ := abelian z p
  out := abelian z p
  mem q _ _ _ := self z q
  congr q _ _ _ _ _ _ := self z q
  additive q _ _ _ _ _ _ := self z q

end SingletonName

theorem groupWitness (ha : ℵ₀ ≤ a) (L : Law) (p : B) :
    ∃ G : GroupName B a, L.holds p G :=
  ⟨_, SingletonName.holds (Test.atom (zeroColor ha)) L p⟩

theorem tensorWitness (ha : ℵ₀ ≤ a) (p : B) :
    ∃ T : TensorName B I a, T.Laws p :=
  ⟨_, SingletonName.tensor_laws (Test.atom (zeroColor ha)) p⟩

end IU1645
end

#print axioms IU1645.groupWitness
#print axioms IU1645.tensorWitness
