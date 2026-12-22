module

public import Successor

@[expose] public section

open Set MeasureTheory Function

namespace InvariantsUniversality.HKLSuccessor

open HKLColoring HKLTerminal

/-- Explicit reusable successor certificate. Old colors are compared after
the given inclusion map, the new color is indexed by the least simultaneous
even cut, and both terminal monotonicity and propagation are stated on the
literal global approximations. -/
structure Transition {X C K : Type*} [MeasurableSpace X]
    [MeasurableSpace C] [MeasurableSpace K]
    (D : Diagram X) {E : Setoid X} {G : Set (X × X)}
    (old : State (C := C) E G) (next : State (C := K) E G)
    (enum : ℕ → ApproxIndex) (j : C → K) (fresh : ℕ → K) where
  cuts : Cuts D old enum
  exactCoarse : next.coarse = refined cuts
  exactLive : next.live = liveAfter old.live cuts.even
  coarseLe : next.coarse ≤ old.coarse
  liveLe : next.live ⊆ old.live
  oldExact : ∀ x : ↥(old.liveᶜ),
    next.color.value ⟨x.val, fun hx => x.property (liveLe hx)⟩ = j (old.color.value x)
  freshExact : ∀ x : ↥(next.liveᶜ), x.val ∈ old.live →
    ∃ k, next.color.value x = fresh k ∧ (enum k).1 % 2 = 0 ∧
      IsTerminal D old.coarse old.live (enum k) ∧ x.val ∈ cuts.even k ∧
      ∀ m < k, x.val ∉ cuts.even m
  terminalMonotone : ∀ a, IsTerminal D old.coarse old.live a →
    IsTerminal D next.coarse next.live a
  terminalPropagation : ∀ (n : ℕ) (p : Global n),
    (∀ q : Global (n+1), OneStep p q → Terminal D q old.coarse old.live) →
    Terminal D p next.coarse next.live

/-- General simultaneous successor in a fixed palette. Taking j = id gives
literal preservation of every old color. Fresh tags need avoid only the old
colors that are actually used, so the same ambient palette can be reused. -/
theorem exists_transition_relabelled
    {X C K : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace C] [MeasurableSpace K]
    {D : Diagram X} {E : Setoid X} {G : Set (X × X)}
    (P : Context D E G) (old : State (C := C) E G) {enum : ℕ → ApproxIndex}
    (henum : Surjective enum) {j : C → K} {fresh : ℕ → K}
    (hj : Measurable j) (hf : Measurable fresh)
    (hji : Set.InjOn j (Set.range old.color.value)) (hfi : Injective fresh)
    (hsep : ∀ x : ↥(old.liveᶜ), ∀ n, j (old.color.value x) ≠ fresh n) :
    ∃ next : State (C := K) E G, Nonempty (Transition D old next enum j fresh) := by
  obtain ⟨step⟩ := exists_successor P old enum
  obtain ⟨col,hOld,hNew⟩ := step.colorStep.relabel hj hf hji hfi hsep
  let next := stateAfter step.cuts col
  refine ⟨next,⟨⟨step.cuts,rfl,rfl,refined_le _,liveAfter_subset _ _,
    hOld,?_,?_,?_⟩⟩⟩
  · intro x hx
    obtain ⟨k,hk,hmin,hcol⟩ := hNew x hx
    have hactive : (enum k).1 % 2 = 0 ∧ IsTerminal D old.coarse old.live (enum k) := by
      by_contra h
      rw [step.cuts.evenInactive k h] at hk
      exact hk
    exact ⟨k,hcol,hactive.1,hactive.2,hk,hmin⟩
  · exact rawTerminal_preserved step.cuts
  · intro n p
    exact rawTerminal_parent_of_all_children step.cuts henum

/-- The original ordinal-block idea with a literal identity on the old
palette, without encoding a transfinite recursion into this successor. -/
theorem exists_transition_fixed_palette
    {X C : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace C]
    {D : Diagram X} {E : Setoid X} {G : Set (X × X)}
    (P : Context D E G) (old : State (C := C) E G) {enum : ℕ → ApproxIndex}
    (henum : Surjective enum) {fresh : ℕ → C}
    (hf : Measurable fresh) (hfi : Injective fresh)
    (hsep : ∀ x : ↥(old.liveᶜ), ∀ n, old.color.value x ≠ fresh n) :
    ∃ next : State (C := C) E G, Nonempty (Transition D old next enum id fresh) :=
  exists_transition_relabelled P old henum measurable_id hf injective_id.injOn hfi hsep

end InvariantsUniversality.HKLSuccessor

end

