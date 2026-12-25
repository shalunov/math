import ReflectionGraphs
import ReflectionConditions

/-! Proposition 16.3.2. Single-host reflection directly from the
Boolean equality, relations and function graphs of a named structure. -/
namespace IU1632
open FirstOrder FirstOrder.Language Cardinal
universe u
variable {B K : Type u} [CompleteBooleanAlgebra B] {L : Language.{u,u}} {p : B}

/-- Read all three tables on the same classes. The resulting host
preserves the forced theory and all forced embeddings. -/
theorem graphReflection [Infinite K] (A : GraphName L p) (hs : A.small K)
    (h : ∃ U : Ultra B, U.holds p ∧ SmallQuotient K U) :
    ∃ (_ : Nonempty (Index B A.X)) (N : Type u) (_ : L.Structure N)
      (U : Ultra B) (c : Index B A.X → N),
      U.holds p ∧ SmallQuotient K U ∧ Nonempty N ∧ #N ≤ #K ∧ Function.Surjective c ∧
      (∀ x y, c x = c y ↔ U.holds (A.E x y)) ∧
      (∀ {n} (r : L.Relations n) x, Structure.RelMap r (c ∘ x) ↔ U.holds (A.R r x)) ∧
      (∀ {n} (f : L.Functions n) x y,
        Structure.funMap f (c ∘ x) = c y ↔ U.holds (A.G f x y)) ∧
      A.host.Reflects p N c := by
  obtain ⟨U, hu, hk⟩ := h
  have hp : ⊥ < p := bot_lt_iff_ne_bot.mpr (fun h => U.bot (h ▸ hu))
  have hn := A.inhabited hp hs
  have hs' := A.host_small hs
  have hn' := A.host.nonempty hp hs'
  refine ⟨hn, A.host.Ground U, inferInstance, U, A.host.cls U,
    hu, hk, ⟨A.host.cls U hn.some⟩, A.host.card_ground hp hs' hu hk,
    Quotient.mk_surjective, ?_, ?_, A.graph_ground U hu, A.host.reflects U hu⟩
  · intro x y
    refine (A.host.cls_eq U x y).trans ?_
    exact ⟨fun h => U.up (le_himp_iff.mp le_rfl) (U.meet h hu),
      fun h => U.up (le_himp_iff.mpr inf_le_left) h⟩
  · intro n r x
    refine (A.host.rel_ground U r x).trans ?_
    exact ⟨U.up inf_le_right, U.meet hu⟩

end IU1632

#print axioms IU1632.graphReflection
