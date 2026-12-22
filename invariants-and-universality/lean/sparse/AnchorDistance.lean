module

public import CorridorReadout
public import ForkDistance

@[expose] public section
universe u
namespace IU.Root
variable {V W : Type u}

/-- Global isometry reduces to anchor-to-anchor pairs if the induced image
fills each actual ambient star outside the anchors. This statement needs no
path representation, degree bounds, or connectedness. -/
theorem anchor_distance_criterion {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) (A : Set V)
    (hstar : ∀ x ∉ A, FillsStar G H f x)
    (ha : ∀ x ∈ A, ∀ y ∈ A, H.edist (f x) (f y) = G.edist x y) :
    PreservesEDist G H f := by
  have hw (n : ℕ) : ∀ x y (p : H.Walk (f x) (f y)), p.length = n →
      G.edist x y ≤ p.length := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have forward (x y : V) (p : H.Walk (f x) (f y)) (hp : p.length = n) (hx : x ∉ A) :
          G.edist x y ≤ p.length := by
        by_cases he : x = y
        · subst y; simp
        obtain ⟨v,hv,q,rfl⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne (f.injective.ne he) p
        have hm : v ∈ f '' G.neighborSet x :=
          (Set.ext_iff.mp (hstar x hx) v).mpr hv
        obtain ⟨z,hz,rfl⟩ := hm
        have hq : q.length < n := by
          simp only [SimpleGraph.Walk.length_cons] at hp
          omega
        have hq' := ih q.length hq z y q rfl
        have hz' : G.edist x z = 1 := SimpleGraph.edist_eq_one_iff_adj.mpr hz
        calc
          _ ≤ G.edist x z + G.edist z y := SimpleGraph.edist_triangle
          _ ≤ 1 + (q.length : ℕ∞) := by rw [hz']; exact add_le_add_right hq' 1
          _ = _ := by simp [SimpleGraph.Walk.length_cons, Nat.cast_add, add_comm]
      intro x y p hp
      by_cases hx : x ∈ A
      · by_cases hy : y ∈ A
        · rw [← ha x hx y hy]
          exact p.edist_le
        · rw [SimpleGraph.edist_comm]
          simpa using forward y x p.reverse (by simpa using hp) hy
      · exact forward x y p hp hx
  intro x y
  refine le_antisymm (edist_le_of_hom f.toHom x y) ?_
  by_cases h : H.Reachable (f x) (f y)
  · obtain ⟨p,hp⟩ := h.exists_walk_length_eq_edist
    rw [← hp]
    exact hw p.length x y p rfl
  · rw [SimpleGraph.edist_eq_top_of_not_reachable h]
    exact le_top

/-- A 1-Lipschitz rank with zero at the chosen starting vertex bounds
extended graph distances below, including disconnected graphs. -/
theorem rank_le_edist {G : SimpleGraph V} (r : V → ℕ∞) {x y : V}
    (h₀ : r x = 0) (hstep : ∀ ⦃a b⦄, G.Adj a b → r b ≤ r a + 1) :
    r y ≤ G.edist x y := by
  have hw {a b : V} (p : G.Walk a b) : r b ≤ r a + p.length := by
    induction p with
    | nil => simp
    | @cons a b c hab p ih =>
      calc
        _ ≤ r b + p.length := ih
        _ ≤ (r a + 1) + p.length := add_le_add_left (hstep hab) _
        _ = _ := by simp [SimpleGraph.Walk.length_cons, Nat.cast_add, add_assoc, add_comm]
  by_cases h : G.Reachable x y
  · obtain ⟨p,hp⟩ := h.exists_walk_length_eq_edist
    rw [← hp]
    simpa [h₀] using hw p
  · rw [SimpleGraph.edist_eq_top_of_not_reachable h]
    exact le_top

#print axioms anchor_distance_criterion
#print axioms rank_le_edist

end IU.Root
