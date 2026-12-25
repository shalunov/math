import PID.Return
import PID.WeakLower
import Mathlib.Algebra.Module.TransferInstance

/-! Attainment of the four minima and all comparisons independent of the
reverse linearization construction. The small index family below uses
all structures on subsets of a fixed carrier of cardinality b. -/

open scoped Cardinal Classical
universe u
namespace PIDVariant
noncomputable section

variable {R : Type u} [CommRing R] {P : Signature.{u}} {a b q : Cardinal.{u}}

structure PackedTensors (R : Type u) [CommRing R] (P : Signature.{u}) (b : Cardinal.{u}) where
  X : P.sorts → Set b.out
  [add : ∀ s, AddCommGroup (X s)]
  [modR : ∀ s, Module R (X s)]
  op : ∀ f : P.Sym, MultilinearMap R (fun i => ↥(X (P.input f i))) (X (P.output f))

attribute [instance] PackedTensors.add PackedTensors.modR

def unpackTensors (D : PackedTensors R P b) : Tensors R P b where
  X s := D.X s
  size _ := (Cardinal.mk_subtype_le _).trans_eq (Cardinal.mk_out _)
  op := D.op

theorem pure_cover_nonempty (R : Type u) [CommRing R] (P : Signature.{u}) (hab : a ≤ b) :
    ∃ q, PureCover R P a b q := by
  refine ⟨#(PackedTensors R P b), PackedTensors R P b, le_rfl, unpackTensors, fun A => ?_⟩
  let j (s : P.sorts) : A.X s ↪ b.out :=
    ((Cardinal.le_def _ _).mp ((A.size s).trans hab |>.trans_eq (Cardinal.mk_out b).symm)).some
  let Z (s : P.sorts) := Set.range (j s)
  let e (s : P.sorts) : Z s ≃ A.X s := (Equiv.ofInjective _ (j s).injective).symm
  let ag (s : P.sorts) : AddCommGroup (Z s) := (e s).addCommGroup
  let mo (s : P.sorts) : Module R (Z s) := (e s).addEquiv.module R
  let d (s : P.sorts) : Z s ≃ₗ[R] A.X s := (e s).addEquiv.linearEquiv R
  let D : PackedTensors R P b := {
    X := Z
    add := ag
    modR := mo
    op := fun f => (d (P.output f)).symm.toLinearMap.compMultilinearMap
      ((A.op f).compLinearMap (fun i => (d (P.input f i)).toLinearMap)) }
  refine ⟨D, fun s => (d s).symm.toLinearMap, fun s => ?_, fun f x => ?_⟩
  · exact pure_of_leftInverse (d s).symm.toLinearMap (d s).toLinearMap (d s).apply_symm_apply
  · change (d (P.output f)).symm (A.op f (fun i => d _ ((d _).symm (x i)))) = _
    simp only [LinearEquiv.apply_symm_apply]
    rfl

theorem attained_inf {C : Cardinal.{u} → Prop} (h : ∃ q, C q) :
    IsLeast {q | C q} (sInf {q | C q}) :=
  ⟨csInf_mem h, fun _ hq => csInf_le (OrderBot.bddBelow _) hq⟩

theorem pure_minimum (R : Type u) [CommRing R] (P : Signature.{u}) (hab : a ≤ b) :
    IsLeast {q | PureCover R P a b q} (PureNumber R P a b) :=
  attained_inf (pure_cover_nonempty R P hab)

theorem tensor_minimum (R : Type u) [CommRing R] (P : Signature.{u}) (hab : a ≤ b) :
    IsLeast {q | TensorCover R P a b q} (TensorNumber R P a b) :=
  attained_inf ⟨_, PureCover.toOrdinary (pure_minimum R P hab).1⟩

theorem binary_minimum (ha : ℵ₀ ≤ a) (hab : a ≤ b) :
    IsLeast {q | BinaryCover a b q} (BinaryNumber a b) :=
  attained_inf (binary_cover_nonempty ha hab)

theorem set_minimum (P : Signature.{u}) [Countable P.sorts] [Countable P.Sym]
    (ha : ℵ₀ ≤ a) (hab : a ≤ b) :
    IsLeast {q | SetCover P a b q} (SetNumber P a b) :=
  attained_inf ⟨_, sorted_set_cover_of_binary ha hab _ (binary_minimum ha hab).1⟩

theorem signature_lower (R : Type u) [CommRing R] [Nontrivial R] [Countable R]
    (P : Signature.{u}) [Countable P.sorts] [Countable P.Sym]
    (ha : ℵ₀ ≤ a) (hab : a ≤ b) :
    SetNumber P a b ≤ TensorNumber R P a b ∧ TensorNumber R P a b ≤ PureNumber R P a b :=
  ⟨(set_minimum P ha hab).2 (TensorCover.toSet (tensor_minimum R P hab).1 ha),
    (tensor_minimum R P hab).2 (PureCover.toOrdinary (pure_minimum R P hab).1)⟩

theorem set_number_return (P : Signature.{u}) [Countable P.sorts] [Countable P.Sym]
    (ha : ℵ₀ ≤ a) (hab : a ≤ b) (hr : SortedReturns P) :
    SetNumber P a b = BinaryNumber a b := by
  exact le_antisymm
    ((set_minimum P ha hab).2 (sorted_set_cover_of_binary ha hab _ (binary_minimum ha hab).1))
    ((binary_minimum ha hab).2 (binary_cover_of_sorted_return ha hab _ hr (set_minimum P ha hab).1))

/-- One R-module with an arbitrary R-bilinear product. The same injection
must commute with both input slots and with the output. -/
abbrev oneSortedBinarySignature : Signature.{u} where
  sorts := PUnit.{u+1}
  Sym := PUnit.{u+1}
  arity := fun _ => 2
  positive := fun _ => by decide
  input := fun _ _ => PUnit.unit
  output := fun _ => PUnit.unit

theorem single_binary_signature_returns : SortedReturns (oneSortedBinarySignature.{u}) :=
  ⟨PUnit.unit,0,1,by decide,⟨0,SortedRoute.start⟩,⟨0,SortedRoute.start⟩⟩

#print axioms binary_minimum
#print axioms set_minimum
#print axioms pure_minimum
#print axioms tensor_minimum
#print axioms signature_lower
#print axioms set_number_return
#print axioms single_binary_signature_returns
end
end PIDVariant
