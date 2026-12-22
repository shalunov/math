module

public import DoubleIsometry
public import InvariantsAndUniversality.Universality.RootValency.ForkFunctor

@[expose] public section
universe u
namespace IU.Root
variable {V W I : Type u}

/-- An adjacency-or-equality map cannot increase extended graph distances. -/
theorem edist_le_of_slack {G : SimpleGraph V} {H : SimpleGraph W} (f : V → W)
    (hf : ∀ ⦃x y⦄, G.Adj x y → H.Adj (f x) (f y) ∨ f x = f y) (x y : V) :
    H.edist (f x) (f y) ≤ G.edist x y := by
  have hwalk {x y : V} (p : G.Walk x y) : H.edist (f x) (f y) ≤ p.length := by
    induction p with
    | nil => simp
    | @cons a b c hab q ih =>
      have hstep : H.edist (f a) (f b) ≤ 1 :=
        SimpleGraph.edist_le_one_iff_adj_or_eq.mpr (hf hab)
      calc
        _ ≤ H.edist (f a) (f b) + H.edist (f b) (f c) := SimpleGraph.edist_triangle
        _ ≤ 1 + (q.length : ℕ∞) := add_le_add hstep ih
        _ = _ := by simp [SimpleGraph.Walk.length_cons, Nat.cast_add, add_comm]
  by_cases h : G.Reachable x y
  · obtain ⟨p,hp⟩ := h.exists_walk_length_eq_edist
    rw [← hp]
    exact hwalk p
  · rw [SimpleGraph.edist_eq_top_of_not_reachable h]
    exact le_top

theorem edist_le_of_hom {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H) (x y : V) :
    H.edist (f x) (f y) ≤ G.edist x y :=
  edist_le_of_slack f (fun {_ _} h => Or.inl (f.map_adj h)) x y

theorem preservesEDist_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    PreservesEDist G H e := by
  intro x y
  refine le_antisymm (edist_le_of_hom e.toHom x y) ?_
  simpa using edist_le_of_hom e.symm.toHom (e x) (e y)

private noncomputable def fanRetract {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) (P : Type u) (y : PaddedFan W P) : PaddedFan V P := by
  classical
  exact if h : ∃ x, fanMap f P x = y then h.choose else none

private theorem fanRetract_leftInv {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) (P : Type u) :
    Function.LeftInverse (fanRetract f P) (fanMap f P) := by
  classical
  intro x
  let h : ∃ z, fanMap f P z = fanMap f P x := ⟨x,rfl⟩
  rw [fanRetract, dite_eq_left h]
  exact (fanMap f P).injective h.choose_spec

private theorem fanRetract_empty {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) (P : Type u) : fanRetract f P none = none :=
  fanRetract_leftInv f P none

private theorem fanRetract_slack {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) (P : Type u) {y z : PaddedFan W P} (h : (paddedFan H P).Adj y z) :
    (paddedFan G P).Adj (fanRetract f P y) (fanRetract f P z) ∨
      fanRetract f P y = fanRetract f P z := by
  classical
  by_cases hy : ∃ x, fanMap f P x = y <;> by_cases hz : ∃ x, fanMap f P x = z
  · rw [fanRetract, dite_eq_left hy, fanRetract, dite_eq_left hz]
    exact Or.inl ((fanMap f P).map_adj_iff.mp (by rw [hy.choose_spec,hz.choose_spec]; exact h))
  · rw [fanRetract, dite_eq_left hy, fanRetract, dite_eq_right hz]
    cases hy.choose
    · exact Or.inr rfl
    · exact Or.inl trivial
  · rw [fanRetract, dite_eq_right hy, fanRetract, dite_eq_left hz]
    cases hz.choose
    · exact Or.inr rfl
    · exact Or.inl trivial
  · rw [fanRetract, dite_eq_right hy, fanRetract, dite_eq_right hz]
    exact Or.inr rfl

variable {A B P : I → Type u}
variable {G : ∀ i, SimpleGraph (A i)} {H : ∀ i, SimpleGraph (B i)}

private noncomputable def forkRetract (f : ∀ i, G i ↪g H i) : RootFork B P → RootFork A P
  | none => none
  | some a => some ⟨a.1, fanRetract (f a.1) (P a.1) a.2⟩

private theorem forkRetract_leftInv (f : ∀ i, G i ↪g H i) :
    Function.LeftInverse (forkRetract (P := P) f) (forkMap f) := by
  rintro (_ | ⟨i,x⟩)
  · rfl
  · change (some ⟨i, fanRetract (f i) (P i) (fanMap (f i) (P i) x)⟩ : RootFork A P) =
      some ⟨i,x⟩
    rw [fanRetract_leftInv]

private theorem forkRetract_slack (f : ∀ i, G i ↪g H i) {x y : RootFork B P}
    (h : (forkGraph H P).Adj x y) :
    (forkGraph G P).Adj (forkRetract f x) (forkRetract f y) ∨
      forkRetract f x = forkRetract f y := by
  rcases x with (_ | ⟨i,x⟩) <;> rcases y with (_ | ⟨j,y⟩)
  · exact False.elim h
  · have hy : y = none := h
    subst y
    exact Or.inl (fanRetract_empty (f j) (P j))
  · have hx : x = none := h
    subst x
    exact Or.inl (fanRetract_empty (f i) (P i))
  · obtain ⟨hij,hh⟩ := h
    change i = j at hij
    subst j
    rcases fanRetract_slack (f i) (P i) hh with h | h
    · exact Or.inl ⟨rfl,h⟩
    · exact Or.inr (congrArg (fun a => (some ⟨i,a⟩ : RootFork A P)) h)

/-- An induced fork map is automatically global-isometric: collapse all unused
points within each branch to that branch's hub. -/
theorem forkMap_preservesEDist (f : ∀ i, G i ↪g H i) :
    PreservesEDist (forkGraph G P) (forkGraph H P) (forkMap f) := by
  intro x y
  refine le_antisymm (edist_le_of_hom (forkMap f).toHom x y) ?_
  have h := edist_le_of_slack (forkRetract (P := P) f) (fun {_ _} h => forkRetract_slack f h)
    (forkMap f x) (forkMap f y)
  rw [forkRetract_leftInv (P := P) f x, forkRetract_leftInv (P := P) f y] at h
  exact h

#print axioms forkMap_preservesEDist

end IU.Root
