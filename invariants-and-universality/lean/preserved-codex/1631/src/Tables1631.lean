import Families1631

/-! The product-table specialization, including every nonempty finite
arity. Neither the sets on the axes nor their cardinalities are replaced. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1631
open Cardinal EastonBV EastonBV.Name IU1632
universe u
variable {B I : Type u} [CompleteBooleanAlgebra B] {κ : Cardinal.{u}}
  {τ : Ordinal.{u}}

def table [Nonempty I] (X : I → Type u) : System.{u} where
  decoder := PUnit.{u+1}
  label := I
  site _ := (i : I) → X i
  domain := X
  slot _ := I
  used _ := inferInstance
  owner _ i := i
  project _ i x := x i

def tableCover (X : I → Type u) (κ : Cardinal.{u}) (τ : Ordinal.{u}) : Prop :=
  ∃ L : τ.ToType → (I → Color κ) → Color κ,
    ∀ a : ((i : I) → X i) → Color κ, ∃ (j : τ.ToType) (f : (i : I) → X i → Color κ),
      ∀ x, a x = L j (fun i => f i (x i))

theorem table_iff [Nonempty I] (X : I → Type u) :
    (table X).ground κ τ ↔ tableCover X κ τ := by
  constructor
  · rintro ⟨L,h⟩
    refine ⟨fun j => L j PUnit.unit,fun a => ?_⟩
    obtain ⟨j,f,hf⟩ := h (fun z => a z.2)
    exact ⟨j,fun i t => f ⟨i,t⟩, fun x => hf ⟨PUnit.unit,x⟩⟩
  · rintro ⟨L,h⟩
    refine ⟨fun j _ => L j,fun a => ?_⟩
    obtain ⟨j,f,hf⟩ := h (fun x => a ⟨PUnit.unit,x⟩)
    refine ⟨j,fun z => f z.1 z.2,?_⟩
    rintro ⟨⟨⟩,x⟩
    exact hf x

theorem table_transfer (hκ : ℵ₀ ≤ κ) (h : #(Index B (Color κ)) = κ)
    [Nonempty I] (X : I → Type u) {p : B} (hp : ⊥ < p) :
    p ≤ (table X).listTruth B κ τ ↔ tableCover X κ τ :=
  (System.transfer hκ h hp).trans (table_iff X)

end IU1631

#print axioms IU1631.table_transfer
