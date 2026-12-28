import IUA41Shuffle

noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal Classical
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open InvariantsUniversality.JPCube (boolXor)
attribute [local instance] boolXor
namespace IUA41


namespace TapeAction

open Shear

/-- b contains the two held tapes and the base. The first tape is
active. -/
def held (a : Cantor) (u : Cantor × Cantor) := pair a (pair u.1 u.2)
def Y (a : Cantor) (u : Triple) := pair (held a u.2) u.1
def masked (e : Addresses) (a : Cantor) (u : Triple) : Triple :=
  (mask e (held a u.2) u.1, u.2)

def row (e : Addresses) (b : Cantor) := physicalRowMaskTape e (physicalRosterInitialMask b)

theorem row_add (e : Addresses) (b c : Cantor) : row e (b+c) = row e b + row e c := by
  funext n
  change (if 0 ≤ (e n).1 then (b+c) (e n).1.toNat else false) =
    (if 0 ≤ (e n).1 then b (e n).1.toNat else false) +
      (if 0 ≤ (e n).1 then c (e n).1.toNat else false)
  split <;> rfl

theorem row_cont (e : Addresses) : Continuous (row e) := by
  apply continuous_pi
  intro n
  unfold row physicalRowMaskTape physicalRosterInitialMask
  split
  · exact continuous_apply _
  · exact continuous_const

theorem mask_eq (e : Addresses) (b x : Cantor) : mask e b x = x + row e b := by
  rw [add_comm]
  rfl

theorem pair_add (x y u v : Cantor) :
    pair (x+u) (y+v) = pair x y + pair u v := by
  funext n
  simp only [pair,physicalInterleaveTape,Pi.add_apply]
  split <;> rfl

def leftHeld (e : Addresses) : Operator where
  run y := row e (pair 0 (pair y 0))
  add x y := by
    rw [← row_add, ← pair_add, ← pair_add, add_zero]
  continuous := (row_cont e).comp (cont_pair continuous_const (cont_pair continuous_id continuous_const))

def rightHeld (e : Addresses) : Operator where
  run z := row e (pair 0 (pair 0 z))
  add x y := by
    rw [← row_add, ← pair_add, ← pair_add, add_zero]
  continuous := (row_cont e).comp (cont_pair continuous_const (cont_pair continuous_const continuous_id))

def param (e : Addresses) (a : Cantor) := row e (pair a (pair 0 0))

theorem param_cont (e : Addresses) : Continuous (param e) :=
  (row_cont e).comp (cont_pair continuous_id continuous_const)

theorem combine (e : Addresses) (a y z : Cantor) :
    param e a + (leftHeld e).run y + (rightHeld e).run z = row e (held a (y,z)) := by
  simp only [param,leftHeld,rightHeld,held,← row_add,← pair_add,add_zero,zero_add]

abbrev Index := Fin 3 ⊕ (PhysicalLetter × Bool × Bool)

def inputs (e : Addresses) : Index → Operator
  | .inl ⟨0,_⟩ => ⟨id, fun _ _ => rfl, continuous_id⟩
  | .inl ⟨1,_⟩ => leftHeld e
  | .inl _ => rightHeld e
  | .inr (s,false,false) => Operator.reindex (Shuffle.left e s)
  | .inr (s,false,true) => Operator.reindex (Shuffle.left e s).symm
  | .inr (s,true,false) => Operator.reindex (Shuffle.right e s)
  | .inr (s,true,true) => Operator.reindex (Shuffle.right e s).symm

theorem unit (e : Addresses) : ∃ i, (inputs e i).run = id := ⟨.inl 0,rfl⟩

variable {e : Addresses} {a : Cantor} {H : (Triple → Triple) → Prop}
  (h : Words (inputs e) (param e a) H)
include h

theorem child (s : PhysicalLetter) : H (first (physicalFreeGroupChild e s)) :=
  h.independent (Shuffle.left e s) (Shuffle.right e s) _
    (h.input ⟨.inr (s,false,false),rfl⟩) (h.input ⟨.inr (s,false,true),rfl⟩)
    (h.input ⟨.inr (s,true,false),rfl⟩) (h.input ⟨.inr (s,true,true),rfl⟩)
    (Shuffle.child_comm e s)

theorem change_mask : H (masked e a) := by
  have hL : H (xy (leftHeld e).run) := h.input ⟨.inl 1,rfl⟩
  have hR : H (xy (rightHeld e).run) := h.input ⟨.inl 2,rfl⟩
  have eq : xz (rightHeld e).run ∘ xy (leftHeld e).run ∘ xy (fun _ => param e a) =
      masked e a := by
    funext u
    simp only [Function.comp_apply,xy,xz,masked,mask_eq]
    rw [← combine e a u.2.1 u.2.2, ← add_assoc, ← add_assoc]
  rw [← eq]
  exact h.chain (h.chain h.translate hL) (h.xz_of hR)

end TapeAction
end IUA41
