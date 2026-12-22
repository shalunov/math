module

public import DoubleSubdivision

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root

variable {V : Type u} {G : SimpleGraph V}

/-- Two edges in the subdivision for one edge in the original graph. -/
def doubleWalk {x y : V} : G.Walk x y →
    (doubleSubdivision G).Walk (.inl x) (.inl y)
  | .nil => .nil
  | .cons h p => .cons (double_adj_mid_left h) (.cons (double_adj_mid_right h) (doubleWalk p))

theorem doubleWalk_length {x y : V} (p : G.Walk x y) :
    (doubleWalk p).length = p.length + p.length := by
  induction p with
  | nil => rfl
  | cons h p ih => simp only [doubleWalk, SimpleGraph.Walk.length_cons, ih]; omega

private def OldTrace (G : SimpleGraph V) {a b : DoubleVertex G}
    (p : (doubleSubdivision G).Walk a b) : Prop :=
  match a with
  | .inl x => ∀ y, b = .inl y → ∃ q : G.Walk x y, q.length + q.length ≤ p.length
  | .inr e => ∀ y, b = .inl y → ∃ z, z ∈ (e : Sym2 V) ∧
      ∃ q : G.Walk z y, q.length + q.length + 1 ≤ p.length

private theorem oldTrace {a b : DoubleVertex G} (p : (doubleSubdivision G).Walk a b) :
    OldTrace G p := by
  induction p with
  | @nil a =>
    cases a with
    | inl x =>
      intro y hy
      have hxy := Sum.inl.inj hy
      subst y
      exact ⟨.nil, Nat.le_refl _⟩
    | inr e =>
      intro y hy
      cases hy
  | @cons a b c hab p ih =>
    cases a with
    | inl x =>
      cases b with
      | inl z => exact False.elim hab
      | inr e =>
        intro y hy
        obtain ⟨z,hz,q,hq⟩ := ih y hy
        have hx : x ∈ (e : Sym2 V) := hab
        by_cases h : x = z
        · subst z
          refine ⟨q, ?_⟩
          simp only [SimpleGraph.Walk.length_cons]
          omega
        · have hxz : G.Adj x z := G.adj_of_mem_incidenceSet h ⟨e.2,hx⟩ ⟨e.2,hz⟩
          refine ⟨.cons hxz q, ?_⟩
          simp only [SimpleGraph.Walk.length_cons]
          omega
    | inr e =>
      cases b with
      | inl z =>
        intro y hy
        obtain ⟨q,hq⟩ := ih y hy
        refine ⟨z,hab,q,?_⟩
        simp only [SimpleGraph.Walk.length_cons]
        omega
      | inr f => exact False.elim hab

/-- Shortening a subdivided walk can discard immediate backtracking. -/
theorem contractDoubleWalk {x y : V}
    (p : (doubleSubdivision G).Walk (.inl x) (.inl y)) :
    ∃ q : G.Walk x y, q.length + q.length ≤ p.length :=
  oldTrace p y rfl

/-- Subdividing each edge once exactly doubles extended graph distances
between original vertices, including disconnected graphs. -/
theorem double_edist_old (G : SimpleGraph V) (x y : V) :
    (doubleSubdivision G).edist (.inl x) (.inl y) = G.edist x y + G.edist x y := by
  apply le_antisymm
  · by_cases h : G.Reachable x y
    · obtain ⟨q,hq⟩ := h.exists_walk_length_eq_edist
      rw [← hq, ← Nat.cast_add, ← doubleWalk_length q]
      exact (doubleWalk q).edist_le
    · simp [SimpleGraph.edist_eq_top_of_not_reachable h]
  · by_cases h : (doubleSubdivision G).Reachable (.inl x) (.inl y)
    · obtain ⟨p,hp⟩ := h.exists_walk_length_eq_edist
      obtain ⟨q,hq⟩ := contractDoubleWalk p
      rw [← hp]
      exact (add_le_add q.edist_le q.edist_le).trans (by exact_mod_cast hq)
    · rw [SimpleGraph.edist_eq_top_of_not_reachable h]
      exact le_top

#print axioms contractDoubleWalk
#print axioms double_edist_old

end IU.Root
