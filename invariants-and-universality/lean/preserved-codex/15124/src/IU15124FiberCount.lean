import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Finite.Basic

/-! The finite counting step for matching positive primitive fibers in §15.12.4. -/

namespace InvariantsUniversality.ResidualDetector.AtomicTest

universe u

/-- Match a complete finite pattern. The two translation laws identify the
nonempty intersections inside a single finite subgroup. Subtracting off
the positive part one index at a time handles all negative conditions. -/
theorem match_fiber {M : Type u} [AddCommGroup M]
    (hf : ∀ s : Finset M, ∃ H : AddSubgroup M, Finite H ∧ ∀ x ∈ s, x ∈ H)
    {k : ℕ} (P Q : Fin k → M → Prop)
    (hp : ∀ i a b c, P i a → P i b → Q i c → Q i (a-b+c))
    (hq : ∀ i a b c, Q i a → Q i b → P i c → P i (a-b+c))
    (he : ∀ S : Set (Fin k), (∃ x, ∀ i ∈ S, P i x) ↔ (∃ x, ∀ i ∈ S, Q i x))
    (x : M) : ∃ y : M, ∀ i, P i x ↔ Q i y := by
  classical
  -- Gather representatives of all nonempty intersections on both sides.
  let w (R : Fin k → M → Prop) (S : Set (Fin k)) :=
    if h : ∃ z, ∀ i ∈ S, R i z then h.choose else x
  have hw (R : Fin k → M → Prop) (S : Set (Fin k))
      (h : ∃ z, ∀ i ∈ S, R i z) : ∀ i ∈ S, R i (w R S) := by
    simp only [w, dite_eq_left h]
    exact h.choose_spec
  obtain ⟨H,hfin,hsub⟩ := hf (insert x
    (Finset.univ.image (w P) ∪ Finset.univ.image (w Q)))
  have hx : x ∈ H := hsub x (Finset.mem_insert_self _ _)
  have hP (S : Set (Fin k)) : w P S ∈ H :=
    hsub _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image_of_mem (w P) (Finset.mem_univ S))))
  have hQ (S : Set (Fin k)) : w Q S ∈ H :=
    hsub _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image_of_mem (w Q) (Finset.mem_univ S))))
  have hs : (H : Set M).Finite := Set.finite_coe_iff.mp hfin
  let block (R : Fin k → M → Prop) (S : Set (Fin k)) (T : Finset (Fin k)) :=
    hs.toFinset.filter fun z => (∀ i ∈ S, R i z) ∧ (∀ i ∈ T, ¬ R i z)
  have mem (R : Fin k → M → Prop) (S : Set (Fin k)) (z : M) :
      z ∈ block R S ∅ ↔ z ∈ H ∧ ∀ i ∈ S, R i z := by
    simp [block]
  -- Translation between the chosen representatives gives inverse bijections.
  have pos (S : Set (Fin k)) : (block P S ∅).card = (block Q S ∅).card := by
    by_cases h : ∃ z, ∀ i ∈ S, P i z
    · have ha := hw P S h
      have hb := hw Q S ((he S).mp h)
      refine Finset.card_bij' (fun z _ => z - w P S + w Q S)
        (fun z _ => z - w Q S + w P S) ?_ ?_ ?_ ?_
      · intro z hz
        obtain ⟨hzH,hzP⟩ := (mem P S z).mp hz
        exact (mem Q S _).mpr ⟨H.add_mem (H.sub_mem hzH (hP S)) (hQ S),
          fun i hi => hp i _ _ _ (hzP i hi) (ha i hi) (hb i hi)⟩
      · intro z hz
        obtain ⟨hzH,hzQ⟩ := (mem Q S z).mp hz
        exact (mem P S _).mpr ⟨H.add_mem (H.sub_mem hzH (hQ S)) (hP S),
          fun i hi => hq i _ _ _ (hzQ i hi) (hb i hi) (ha i hi)⟩
      · intro z _; rw [add_sub_cancel_right, sub_add_cancel]
      · intro z _; rw [add_sub_cancel_right, sub_add_cancel]
    · have hempty : block P S ∅ = block Q S ∅ := by
        ext z
        rw [mem, mem]
        exact ⟨fun a => (h ⟨z,a.2⟩).elim, fun b => (h ((he S).mpr ⟨z,b.2⟩)).elim⟩
      rw [hempty]
  -- Partition a block into the positive and negative cases for the next index.
  have split (R : Fin k → M → Prop) (S : Set (Fin k)) (T : Finset (Fin k)) (i : Fin k) :
      (block R (insert i S) T).card + (block R S (insert i T)).card = (block R S T).card := by
    have yes : block R (insert i S) T = (block R S T).filter (R i) := by
      ext z
      simp [block, and_left_comm, and_comm]
    have no : block R S (insert i T) = (block R S T).filter (fun z => ¬ R i z) := by
      ext z
      simp [block, and_assoc, and_left_comm, and_comm]
    rw [yes, no]
    exact Finset.card_filter_add_card_filter_not (R i)
  have count (T : Finset (Fin k)) (S : Set (Fin k)) :
      (block P S T).card = (block Q S T).card := by
    induction T using Finset.induction_on generalizing S with
    | empty => exact pos S
    | @insert i T _ ih =>
      apply Nat.add_left_cancel (n := (block P (insert i S) T).card)
      rw [split, ih S, ih (insert i S), split]
  let S : Set (Fin k) := {i | P i x}
  let T := Finset.univ.filter fun i => ¬ P i x
  have hpos : 0 < (block P S T).card := by
    apply Finset.card_pos.mpr
    exact ⟨x, Finset.mem_filter.mpr ⟨hs.mem_toFinset.mpr hx, fun _ hi => hi,
      fun _ hi => (Finset.mem_filter.mp hi).2⟩⟩
  rw [count T S] at hpos
  obtain ⟨y,hy⟩ := Finset.card_pos.mp hpos
  obtain ⟨_,hyP,hyN⟩ := Finset.mem_filter.mp hy
  exact ⟨y,fun i => ⟨fun h => hyP i h,fun h => by
    by_contra hn
    exact hyN i (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hn⟩) h⟩⟩

end InvariantsUniversality.ResidualDetector.AtomicTest

#print axioms InvariantsUniversality.ResidualDetector.AtomicTest.match_fiber
