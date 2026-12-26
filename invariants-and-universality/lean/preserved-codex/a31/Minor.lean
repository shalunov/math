import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Unrestricted graph minors

`Minor H G` is oriented from the minor to its host. Connectedness in the
induced graph includes nonemptiness. Neither branch sets nor the family
of branch sets need be finite. Extra host edges can always be deleted.
-/

open SimpleGraph

namespace CofiniteChain

universe u v
variable {V : Type u} {W : Type v}

def Minor (H : SimpleGraph V) (G : SimpleGraph W) : Prop :=
  ∃ S : V → Set W, (∀ v, (G.induce (S v)).Connected) ∧
    (∀ ⦃x y⦄, x ≠ y → Disjoint (S x) (S y)) ∧
    (∀ ⦃x y⦄, H.Adj x y → ∃ a ∈ S x, ∃ b ∈ S y, G.Adj a b)

theorem Minor.of_injective {H : SimpleGraph V} {G : SimpleGraph W}
    (f : V → W) (hf : Function.Injective f)
    (ha : ∀ ⦃x y⦄, H.Adj x y → G.Adj (f x) (f y)) : Minor H G := by
  refine ⟨fun x => {f x}, fun _ => Connected.of_subsingleton, ?_, ?_⟩
  · intro x y hxy
    exact Set.disjoint_singleton.mpr (fun h => hxy (hf h))
  · intro x y hxy
    exact ⟨f x, rfl, f y, rfl, ha hxy⟩

theorem Minor.refl (G : SimpleGraph V) : Minor G G :=
  Minor.of_injective id Function.injective_id (fun _ _ h => h)

end CofiniteChain
