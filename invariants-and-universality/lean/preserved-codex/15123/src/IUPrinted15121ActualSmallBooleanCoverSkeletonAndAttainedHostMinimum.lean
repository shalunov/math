import IUPrinted15121ActualNonabelianBooleanPowerHostNumbers
import Mathlib.Logic.Equiv.Set
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.SetTheory.Cardinal.Basic

open Set
open scoped Cardinal

namespace InvariantsUniversality.ResidualDetector

universe u v
noncomputable section

/-- Actual Boolean structures on subsets of one representative of «λ».
The type of codes, as well as every coded host, is in the original universe. -/
structure SmallBooleanCoverCode («λ» : Cardinal.{u}) where
  slots : Set «λ».out
  operations : BooleanAlgebra ↥slots
  nontrivial : Nontrivial ↥slots

namespace SmallBooleanCoverCode

variable {«λ» : Cardinal.{u}}

def host (i : SmallBooleanCoverCode «λ») : BooleanCarrier.{u} where
  Carrier := ↥i.slots
  instBoolean := i.operations
  instNontrivial := i.nontrivial

theorem host_card_le (i : SmallBooleanCoverCode «λ») : #(i.host.Carrier) ≤ «λ» := by
  have hb : #(↥i.slots) ≤ #«λ».out := Cardinal.mk_le_of_injective
    (show Function.Injective (fun x : ↥i.slots => x.val) from Subtype.val_injective)
  exact hb.trans (Cardinal.mk_out «λ»).le

/-- Transport the given Boolean operations to the range of an actual
injection into «λ».out. They are not the ambient set operations. -/
theorem represents_every_small_boolean {B : Type u} [BooleanAlgebra B] [Nontrivial B]
    (hB : #B ≤ «λ») :
    ∃ (i : SmallBooleanCoverCode «λ») (e : BoundedLatticeHom B i.host.Carrier), Function.Injective e := by
  let g : B ↪ «λ».out := Classical.choice ((Cardinal.le_def B «λ».out).mp
    (hB.trans (Cardinal.mk_out «λ»).ge))
  let S : Set «λ».out := Set.range (fun b : B => g b)
  let e : B ≃ ↥S := Equiv.ofInjective (fun b : B => g b) g.injective
  let operations : BooleanAlgebra ↥S := e.symm.booleanAlgebra
  let _ : BooleanAlgebra ↥S := operations
  let i : SmallBooleanCoverCode «λ» := ⟨S,operations,e.symm.nontrivial⟩
  let o : B ≃o ↥S := {
    toEquiv := e
    map_rel_iff' := by
      intro b c
      change e.symm (e b) ≤ e.symm (e c) ↔ b ≤ c
      simp only [Equiv.symm_apply_apply] }
  exact ⟨i,(o : BoundedLatticeHom B ↥S),o.injective⟩

end SmallBooleanCoverCode

/-- A set-sized actual cover, using no larger host universe and retaining
the original independent guest/host bounds «λ» and κ. -/
theorem actual_small_boolean_cover_family («λ» κ : Cardinal.{u}) (hlamκ : «λ» ≤ κ) :
    BooleanCoverFamily «λ» κ (SmallBooleanCoverCode.host («λ» := «λ»)) := by
  refine ⟨fun i => i.host_card_le.trans hlamκ,?_⟩
  intro B _ _ hB
  exact SmallBooleanCoverCode.represents_every_small_boolean hB

theorem booleanHostCosts_nonempty_of_le («λ» κ : Cardinal.{u}) (hlamκ : «λ» ≤ κ) :
    (BooleanHostCosts «λ» κ).Nonempty :=
  ⟨#(SmallBooleanCoverCode «λ»),SmallBooleanCoverCode «λ»,SmallBooleanCoverCode.host,rfl,
    actual_small_boolean_cover_family «λ» κ hlamκ⟩

/-- With the original nontrivial-Boolean convention, no nontrivial
guest exists below size two, so the empty family really is permitted. -/
theorem booleanHostCosts_zero_of_guest_bound_le_one («λ» κ : Cardinal.{u}) (hlam : «λ» ≤ 1) :
    (0 : Cardinal.{u}) ∈ BooleanHostCosts «λ» κ := by
  let H : PEmpty.{u+1} → BooleanCarrier.{u} := fun i => i.elim
  refine ⟨PEmpty.{u+1},H,Cardinal.mk_eq_zero_iff.mpr ⟨fun i => i.elim⟩,?_⟩
  constructor
  · intro i
    exact i.elim
  · intro B _ _ hB
    have h : 1 < #B := Cardinal.one_lt_iff_nontrivial.mpr inferInstance
    exact (not_le_of_gt h (hB.trans hlam)).elim

theorem booleanHostCosts_zero_notMem_of_guest
    {«λ» κ : Cardinal.{u}} {B : Type u} [BooleanAlgebra B] [Nontrivial B] (hB : #B ≤ «λ») :
    (0 : Cardinal.{u}) ∉ BooleanHostCosts «λ» κ := by
  rintro ⟨ι,H,hι,hc⟩
  have he := Cardinal.mk_eq_zero_iff.mp hι
  obtain ⟨i,_,_⟩ := hc.2 B hB
  exact he.false i

/-- The infimum is an actual attained cost, not an infimum of an empty
class of families. Cardinal well-ordering supplies the minimum. -/
theorem booleanHostCosts_minimum_attained («λ» κ : Cardinal.{u}) (hlamκ : «λ» ≤ κ) :
    IsLeast (BooleanHostCosts «λ» κ) (sInf (BooleanHostCosts «λ» κ)) :=
  isLeast_csInf (booleanHostCosts_nonempty_of_le «λ» κ hlamκ)

theorem booleanHostCosts_minimum_pos_of_infinite_guest_bound
    («λ» κ : Cardinal.{u}) (hlam : Cardinal.aleph0 ≤ «λ») (hlamκ : «λ» ≤ κ) :
    0 < sInf (BooleanHostCosts «λ» κ) := by
  let B := ULift.{u} Bool
  let e : B ≃ Bool := Equiv.ulift
  let _ : BooleanAlgebra B := e.booleanAlgebra
  let _ : Nontrivial B := e.nontrivial
  let _ : Finite B := Finite.of_injective e e.injective
  have hB : #B ≤ «λ» := (Cardinal.lt_aleph0_of_finite B).le.trans hlam
  refine pos_iff_ne_zero.mpr (fun he => ?_)
  have hz := (booleanHostCosts_minimum_attained «λ» κ hlamκ).1
  rw [he] at hz
  exact booleanHostCosts_zero_notMem_of_guest (κ := κ) hB hz

/-- The genuine attained numerical equality for the printed nonabelian
Boolean-power clause, reusing the two original directions at the same
«λ» and κ. This does not claim the residual or elementary clauses. -/
theorem printed_nonabelian_boolean_power_host_minimum_attained
    {σ : Signature.{v}} [Finite σ.Op] {A : Type u} [Finite A] [AlgebraOf σ A]
    (T : Set (Equation σ)) (hA : ModelsEquations T A) (hT : EquationsCongruenceModular T A)
    (hδ : ∃ a b : A, (Congruence.totalCommutator (σ := σ) (A := A)).Rel a b ∧ a ≠ b)
    («λ» κ : Cardinal.{u}) (hlam : Cardinal.aleph0 ≤ «λ») (hlamκ : «λ» ≤ κ) :
    let b := sInf (BooleanHostCosts «λ» κ)
    0 < b ∧ IsLeast (BooleanHostCosts «λ» κ) b ∧
      IsLeast (BooleanPowerHostCosts (σ:=σ) A «λ» κ) b ∧ sInf (BooleanPowerHostCosts (σ:=σ) A «λ» κ) = b := by
  dsimp only
  have heq := printed_nonabelian_boolean_power_host_costs T hA hT hδ «λ» κ hlam hlamκ
  have hmin := booleanHostCosts_minimum_attained «λ» κ hlamκ
  refine ⟨booleanHostCosts_minimum_pos_of_infinite_guest_bound «λ» κ hlam hlamκ,hmin,?_,?_⟩
  · rw [heq]
    exact hmin
  · exact congrArg (fun s : Set Cardinal.{u} => sInf s) heq

end
end InvariantsUniversality.ResidualDetector

#print axioms InvariantsUniversality.ResidualDetector.actual_small_boolean_cover_family
#print axioms InvariantsUniversality.ResidualDetector.booleanHostCosts_minimum_attained
#print axioms InvariantsUniversality.ResidualDetector.printed_nonabelian_boolean_power_host_minimum_attained
