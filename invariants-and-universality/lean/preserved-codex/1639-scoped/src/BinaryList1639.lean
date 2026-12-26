module
public import UniformArrayCoreExact
public import Mathlib.Data.Fin.VecNotation

/-! Curried Boolean decoders and the public binary array minimum.
The ordinal index can be zero and need not be an initial ordinal. -/
set_option autoImplicit false
set_option warningAsError true

@[expose] public section
namespace IU1639

open scoped Cardinal
open IU.Root.Packing

universe u

/-- Row and column labels are arbitrary functions into the same label space.
A single list entry must recover all cells of the target. -/
def binaryList (κ : Cardinal.{u}) (τ : Ordinal.{u}) : Prop :=
  ∃ L : τ.ToType → Slot κ → Slot κ → Bool,
    ∀ A : Slot κ → Slot κ → Bool,
      ∃ (i : τ.ToType) (r c : Slot κ → Slot κ),
        ∀ x y, A x y = L i (r x) (c y)

theorem binaryList_iff {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (τ : Ordinal.{u}) :
    binaryList κ τ ↔ ArrayNumber 2 κ κ Bitslot.{u} ≤ τ.card := by
  classical
  have pair (v : Fin 2 → Slot κ) : ![v 0,v 1] = v := by
    funext k
    rcases (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) k with rfl | rfl <;> rfl
  rw [← arrayCover_iff_number hκ le_rfl]
  constructor
  · rintro ⟨L,hL⟩
    let T (i : τ.ToType) : IU.Root.Packing.Array 2 κ Bitslot.{u} :=
      fun v => ⟨L i (v 0) (v 1)⟩
    refine ⟨Set.range T, Cardinal.mk_range_le.trans_eq (Cardinal.mk_toType τ), ?_⟩
    intro A
    obtain ⟨i,r,c,h⟩ := hL (fun x y => (A ![x,y]).down)
    refine ⟨T i, ⟨i,rfl⟩, ![r,c], ?_⟩
    intro v
    apply ULift.ext
    have hv := h (v 0) (v 1)
    rw [pair v] at hv
    exact hv.symm
  · rintro ⟨S,hS,hcov⟩
    obtain ⟨H₀,h₀,_⟩ := hcov (fun _ => ⟨false⟩)
    have : Nonempty S := ⟨⟨H₀,h₀⟩⟩
    obtain ⟨e⟩ := (Cardinal.le_def S τ.ToType).mp (hS.trans_eq (Cardinal.mk_toType τ).symm)
    refine ⟨fun i x y => ((Function.invFun e i).val ![x,y]).down, ?_⟩
    intro A
    obtain ⟨H,hH,l,hl⟩ := hcov (fun v => ⟨A (v 0) (v 1)⟩)
    let s : S := ⟨H,hH⟩
    refine ⟨e s, l 0, l 1, ?_⟩
    intro x y
    change A x y = ((Function.invFun e (e s)).val ![l 0 x,l 1 y]).down
    rw [Function.leftInverse_invFun e.injective s]
    have hv := hl ![x,y]
    rw [← pair (fun k => l k (![x,y] k))] at hv
    exact congrArg ULift.down hv.symm

end IU1639

#print axioms IU1639.binaryList
#print axioms IU1639.binaryList_iff
