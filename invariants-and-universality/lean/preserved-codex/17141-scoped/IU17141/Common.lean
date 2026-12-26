import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Finset.Card

/-! Common interfaces. The finite neighbor witness is essential even when the
vertex type is infinite. Ordinary embeddings only need to carry edges. -/

namespace PlanarHost

universe u v

def Bounded {V : Type u} (G : SimpleGraph V) (D : ℕ) : Prop :=
  ∀ x, ∃ s : Finset V, (∀ y, y ∈ s ↔ G.Adj x y) ∧ s.card ≤ D

def Ordinary {V : Type u} {W : Type v} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ f : V ↪ W, ∀ x y, G.Adj x y → H.Adj (f x) (f y)

/-- An edge cover by outgoing stars. Our Hall construction chooses exactly
one endpoint for each edge. Only the cover property is used by the masks. -/
def Oriented {V : Type u} (G : SimpleGraph V) (a : ℕ) : Prop :=
  ∃ f : V → Finset V, (∀ x, (f x).card ≤ a) ∧
    ∀ x y, G.Adj x y ↔ y ∈ f x ∨ x ∈ f y

theorem Bounded.mono {V : Type u} {G : SimpleGraph V} {b c : ℕ}
    (h : Bounded G b) (hbc : b ≤ c) : Bounded G c := by
  intro x
  obtain ⟨s, hs, hb⟩ := h x
  exact ⟨s, hs, hb.trans hbc⟩

end PlanarHost
