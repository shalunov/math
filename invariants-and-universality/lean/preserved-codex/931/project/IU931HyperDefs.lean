import IU931Diagrams

/-! Coordinates for variable-arity finite configurations. -/
namespace InvariantsUniversality.ProductsAndOrbit931
open HKLTerminal Set

universe u

def cutBox (a : ℕ → ℕ) (n : ℕ) (x : Baire) : Baire :=
  fun j => if j < n then x j % (a j + 2) else 0

def finiteRead (a : ℕ → ℕ) (n : ℕ) (p : Baire → Baire) : Prop :=
  ∀ x y, (∀ j < n, x j % (a j + 2) = y j % (a j + 2)) → p x = p y

theorem read_cut {a : ℕ → ℕ} {n : ℕ} {p : Baire → Baire} (h : finiteRead a n p)
    (x : Baire) : p (cutBox a n x) = p x :=
  h _ _ fun j hj => by simp [cutBox,hj]

theorem finite_cutBox (a : ℕ → ℕ) (n : ℕ) : (range (cutBox a n)).Finite := by
  let L := (j : Fin n) → Fin (a j + 2)
  let f (l : L) : Baire := fun j => if h : j < n then (l ⟨j,h⟩).val else 0
  apply (finite_range f).subset
  rintro _ ⟨x,rfl⟩
  refine ⟨fun j => ⟨x j % (a j + 2),Nat.mod_lt _ (by omega)⟩,?_⟩
  funext j
  by_cases h : j < n <;> simp [cutBox,f,h]

def cutOut (n : ℕ) (x : Baire) : Baire := fun j => if j < n then x j else 0

end InvariantsUniversality.ProductsAndOrbit931
