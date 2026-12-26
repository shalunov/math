import IU17141.Common
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Basic.Countable.Basic

/-! Connecting the induced host, planar-bounded-hosts.tex lines 126–129.
One representative per connected component is attached to a fresh ray. -/

namespace PlanarHost

open Finset SimpleGraph Sum

universe v
variable {W : Type v}

/-- The ray meets each component via exactly its chosen representative.
The index map will be injective, so at most one old vertex meets a given ray point. -/
private def rayAdj (H : SimpleGraph W) (index : W → ℕ) : W ⊕ ℕ → W ⊕ ℕ → Prop
  | inl x, inl y => H.Adj x y
  | inl x, inr n | inr n, inl x => (H.connectedComponentMk x).out = x ∧ index x = n
  | inr m, inr n => m + 1 = n ∨ n + 1 = m

private def rayJoin (H : SimpleGraph W) (index : W → ℕ) : SimpleGraph (W ⊕ ℕ) where
  Adj := rayAdj H index
  symm.symm := by
    rintro (x | m) (y | n) h
    · exact H.symm.symm _ _ h
    · exact h
    · exact h
    · exact Or.symm h
  loopless.irrefl := by
    rintro (x | m) h
    · exact H.loopless.irrefl x h
    · change m + 1 = m ∨ m + 1 = m at h
      omega

private def intoRayJoin (H : SimpleGraph W) (index : W → ℕ) : H ↪g rayJoin H index where
  toFun := inl
  inj' := inl_injective
  map_rel_iff' := Iff.rfl

private theorem rayJoin_connected (H : SimpleGraph W) (index : W → ℕ) :
    (rayJoin H index).Connected := by
  have ray (n : ℕ) : (rayJoin H index).Reachable (inr 0) (inr n) := by
    induction n with
    | zero => exact .rfl
    | succ n ih =>
      have step : (rayJoin H index).Adj (inr n) (inr (n+1)) := Or.inl rfl
      exact ih.trans step.reachable
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨inr 0, ?_⟩
  rintro (x | n)
  · let C := H.connectedComponentMk x
    have rep : H.connectedComponentMk C.out = C := C.out_eq
    have attach : (rayJoin H index).Adj (inr (index C.out)) (inl C.out) :=
      And.intro (congrArg (fun c : H.ConnectedComponent => c.out) rep) rfl
    have back : H.Reachable C.out x := ConnectedComponent.exact rep
    exact ((ray _).trans attach.reachable).trans (back.map (intoRayJoin H index).toHom)
  · exact ray n

private theorem neighborCover {J : SimpleGraph W} {p : W} {b : ℕ} (s : Finset W)
    (hs : s.card ≤ b) (hc : ∀ q, J.Adj p q → q ∈ s) :
    ∃ t : Finset W, (∀ q, q ∈ t ↔ J.Adj p q) ∧ t.card ≤ b := by
  classical
  refine ⟨s.filter (J.Adj p), ?_, (card_filter_le _ _).trans hs⟩
  intro q
  rw [mem_filter]
  exact ⟨And.right, fun h => ⟨hc q h, h⟩⟩

private theorem rayJoin_bounded {H : SimpleGraph W} {D : ℕ} (hb : Bounded H D)
    {index : W → ℕ} (hi : Function.Injective index) :
    Bounded (rayJoin H index) (max (D + 1) 3) := by
  classical
  rintro (x | n)
  · obtain ⟨s, hs, hD⟩ := hb x
    refine neighborCover (insert (inr (index x)) (s.image inl)) ?_ ?_
    · exact (card_insert_le _ _).trans
        ((Nat.add_le_add_right (card_image_le.trans hD) 1).trans (le_max_left _ _))
    · rintro (y | m) h
      · exact mem_insert_of_mem (mem_image.mpr ⟨y, (hs y).mpr h, rfl⟩)
      · exact mem_insert.mpr (.inl (congrArg inr h.2.symm))
  · -- The default value for an unused index is removed by filtering.
    let pick : ℕ → W ⊕ ℕ := Function.extend index inl (fun _ => inr 0)
    refine neighborCover {pick n, inr (n + 1), inr (n - 1)}
      (card_le_three.trans (le_max_right _ _)) ?_
    rintro (y | m) h
    · apply mem_insert.mpr
      left
      rw [← h.2]
      exact (hi.extend_apply inl (fun _ => inr 0) y).symm
    · change n + 1 = m ∨ m + 1 = n at h
      apply mem_insert_of_mem
      rw [mem_insert, mem_singleton]
      rcases h with h | h
      · exact .inl (congrArg inr h.symm)
      · exact .inr (congrArg inr (show m = n - 1 by omega))

/-- A connected extension with at most one extra neighbor at each old vertex
and degree at most three on the ray, including when the old host is empty. -/
theorem connect [Countable W] {H : SimpleGraph W} {D : ℕ} (hb : Bounded H D) :
    ∃ J : SimpleGraph (W ⊕ ℕ), J.Connected ∧ Bounded J (max (D + 1) 3) ∧
      Nonempty (H ↪g J) := by
  obtain ⟨index, hi⟩ := exists_injective_nat W
  exact ⟨rayJoin H index, rayJoin_connected H index, rayJoin_bounded hb hi,
    ⟨intoRayJoin H index⟩⟩

end PlanarHost
