import Minor

/-! Composition of branch-set models, with no cardinality assumptions. -/

open SimpleGraph

namespace CofiniteChain

universe u v w

variable {V : Type u} {W : Type v} {X : Type w}
  {H : SimpleGraph V} {G : SimpleGraph W} {K : SimpleGraph X}

private def combined (s : Set W) (T : W → Set X) : Set X :=
  {a | ∃ i ∈ s, a ∈ T i}

/-- Lift a walk of indices. Each step uses one edge between branches,
and the walks inside branches connect its endpoints to the chosen vertices. -/
private lemma combined_connected {s : Set W} (hs : (G.induce s).Connected)
    {T : W → Set X} (hT : ∀ i, (K.induce (T i)).Connected)
    (he : ∀ ⦃i j⦄, G.Adj i j → ∃ a ∈ T i, ∃ b ∈ T j, K.Adj a b) :
    (K.induce (combined s T)).Connected := by
  have within (i : s) (a b : combined s T) (ha : a.val ∈ T i) (hb : b.val ∈ T i) :
      (K.induce (combined s T)).Reachable a b := by
    have sub : T i ≤ combined s T := fun _ hx => ⟨i, i.property, hx⟩
    exact ((hT i) ⟨_, ha⟩ ⟨_, hb⟩).map (K.induceHomOfLE sub).toHom
  have liftWalk {i j : s} (p : (G.induce s).Walk i j) :
      ∀ (a b : combined s T), a.val ∈ T i → b.val ∈ T j →
        (K.induce (combined s T)).Reachable a b := by
    induction p with
    | nil => exact within _
    | @cons i j l hij _ ih =>
      intro a b ha hb
      obtain ⟨x, hx, y, hy, hxy⟩ := he (i := i) (j := j) hij
      let x' : combined s T := ⟨x, i, i.property, hx⟩
      let y' : combined s T := ⟨y, j, j.property, hy⟩
      have edge : (K.induce (combined s T)).Adj x' y' := hxy
      exact (within i a x' ha hx).trans (edge.reachable.trans (ih y' b hy hb))
  rw [connected_iff]
  constructor
  · intro a b
    obtain ⟨i, hi, ha⟩ := a.property
    obtain ⟨j, hj, hb⟩ := b.property
    obtain ⟨p⟩ := hs ⟨i, hi⟩ ⟨j, hj⟩
    exact liftWalk p a b ha hb
  · obtain ⟨i⟩ := hs.nonempty
    obtain ⟨a⟩ := (hT i).nonempty
    exact ⟨⟨a, i, i.property, a.property⟩⟩

theorem Minor.trans (h : Minor H G) (k : Minor G K) : Minor H K := by
  obtain ⟨S, hS, dS, eS⟩ := h
  obtain ⟨T, hT, dT, eT⟩ := k
  refine ⟨fun v => combined (S v) T, fun v => combined_connected (hS v) hT eT, ?_, ?_⟩
  · intro v w hvw
    apply Set.disjoint_left.mpr
    rintro x ⟨i, hi, hx⟩ ⟨j, hj, hy⟩
    have hij : i ≠ j := fun e => Set.disjoint_left.mp (dS hvw) hi (e.symm ▸ hj)
    exact Set.disjoint_left.mp (dT hij) hx hy
  · intro v w hvw
    obtain ⟨i, hi, j, hj, hij⟩ := eS hvw
    obtain ⟨x, hx, y, hy, hxy⟩ := eT hij
    exact ⟨x, ⟨i, hi, hx⟩, y, ⟨j, hj, hy⟩, hxy⟩

end CofiniteChain
