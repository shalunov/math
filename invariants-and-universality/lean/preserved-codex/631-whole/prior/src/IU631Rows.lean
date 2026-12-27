import IU631Scope

open IU823
open ZFSet (pair)
open InvariantsUniversality.Chapter6.Thinning (E0)
noncomputable section
namespace IU631
open scoped Classical
set_option maxHeartbeats 1000000
universe u v
variable {M : U} {Z : TransitiveZF M} {α : Type u} {β : Type v}
variable {A : Box Z α} {B : Box Z β} {n : ℕ}

variable {κ : Ordinal.{0}} {h : κ.toZFSet ∈ M} {b : Tag κ → ℕ} {w : U}

open InvariantsUniversality.Chapter6.Thinning (Grid)

/-- Restrict a chosen family from the singleton receiver to the actual model reals.
The bit relation must be an internal set. The ambient existence theorem does not
itself state this. -/
theorem realizeCoded {T : ∀ p : Chart, Cover Z p}
    (f : ℕ → (ℕ → Bool) → ℕ → Bool)
    (red : ∀ j, Continuous (f j) ∧ Function.Injective (f j) ∧
      ∀ x y, E0 (f j x) (f j y) ↔ E0 x y)
    (pass : ∀ (p : Chart) (j : ℕ) (x : Bool → Grid),
      (∀ k, p.mark = some k → ¬ E0 (x false k) (x true k)) →
      (fun a : Slots p => f a.val.1 (x a.val.2 a.val.1)) ∈ (T p).opens j)
    (codeIn : D (((N Z).prod (C Z)).prod (N Z))
      (fun a => f a.1.1 a.1.2.val a.2 = true)) :
    ∃ R : RowsIn Z, Passes R T ∧ ∀ j x, (R.row j x).val = f j x.val := by
  have v := V.real (A:=(N Z).prod (C Z)) (x:=fun a => f a.1 a.2.val) codeIn
  let row := fun j (x : RealM M) => (⟨f j x.val,v.memM (j,x)⟩ : RealM M)
  let R : RowsIn Z := ⟨row,v,fun j x y => (red j).2.2 x.val y.val⟩
  exact ⟨R,fun p j x e => pass p j (fun c k => (x c k).val) e,fun _ _ => rfl⟩

end IU631
