import IU17141.Common
import Mathlib.Basic.Countable.Basic
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Logic.Equiv.List
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Finite masks for induced embeddings, planar-bounded-hosts.tex lines 111–126.
The conversion is independent of the cardinality of the ordinary host. -/

namespace PlanarHost

open Finset

universe u v
variable {V : Type u} {W : Type v}

/-- A mask records at most `a` neighbors of its base vertex. -/
def Mask (H : SimpleGraph W) (a : ℕ) :=
  {p : W × Finset W // p.2.card ≤ a ∧ ∀ y ∈ p.2, H.Adj p.1 y}

instance (H : SimpleGraph W) (a : ℕ) [Countable W] : Countable (Mask H a) := by
  unfold Mask
  infer_instance

/-- Either endpoint may record the edge. -/
def maskGraph (H : SimpleGraph W) (a : ℕ) : SimpleGraph (Mask H a) where
  Adj p q := q.1.1 ∈ p.1.2 ∨ p.1.1 ∈ q.1.2
  symm.symm _ _ h := h.symm
  loopless.irrefl p h := (p.2.2 p.1.1 (h.elim id id)).ne rfl

/-- Lift an ordinary copy by storing precisely the images of the outneighbors. -/
theorem maskEmbed {G : SimpleGraph V} {H : SimpleGraph W} {a : ℕ}
    (f : V ↪ W) (hf : ∀ x y, G.Adj x y → H.Adj (f x) (f y))
    (ho : Oriented G a) : Nonempty (G ↪g maskGraph H a) := by
  obtain ⟨out, size, readback⟩ := ho
  let lift : V → Mask H a := fun x =>
    ⟨(f x, (out x).map f), by
      constructor
      · exact (card_map f).le.trans (size x)
      · intro y hy
        obtain ⟨z, hz, rfl⟩ := mem_map.mp hy
        exact hf x z ((readback x z).mpr (.inl hz))⟩
  refine ⟨{ toFun := lift, inj' := ?_, map_rel_iff' := ?_ }⟩
  · intro x y hxy
    exact f.injective (congrArg (fun p : Mask H a => p.1.1) hxy)
  · intro x y
    change (f y ∈ (out x).map f ∨ f x ∈ (out y).map f) ↔ G.Adj x y
    rw [mem_map' f, mem_map' f, readback]

/-- The two sums count unrestricted masks and masks containing a prescribed point,
respectively. An ordinary host of degree zero stays edgeless. -/
def budget (D a : ℕ) : ℕ :=
  if D = 0 then 0 else
    a * (∑ j ∈ range (a + 1), D.choose j) + D * (∑ j ∈ range a, (D - 1).choose j)

@[simp] theorem budget_zero (a : ℕ) : budget 0 a = 0 := by simp [budget]

private theorem chooseSum_le {n D : ℕ} (hn : n ≤ 1 + D) (k : ℕ) :
    (∑ j ∈ range k, n.choose j) ≤ k * (1 + D) ^ (k - 1) := by
  calc
    _ ≤ ∑ _j ∈ range k, (1 + D) ^ (k - 1) := by
      apply sum_le_sum
      intro j hj
      have hj' := mem_range.mp hj
      exact (Nat.choose_le_pow n j).trans ((Nat.pow_le_pow_left hn j).trans
        (Nat.pow_le_pow_right (by omega) (by omega)))
    _ = _ := by simp

theorem budget_le {D a : ℕ} (ha : a = 2 ∨ a = 3) :
    budget D a ≤ 20 * (1 + D) ^ a := by
  unfold budget
  split
  · exact Nat.zero_le _
  · have hout := chooseSum_le (D := D) (n := D) (by omega) (a + 1)
    rw [Nat.add_sub_cancel] at hout
    have hin := chooseSum_le (D := D) (n := D - 1) (by omega) a
    refine (Nat.add_le_add (Nat.mul_le_mul_left a hout)
      (Nat.mul_le_mul (show D ≤ 1 + D by omega) hin)).trans ?_
    rw [← Nat.mul_assoc, Nat.mul_left_comm (1 + D) a, Nat.mul_comm (1 + D),
      ← Nat.pow_succ, show (a - 1).succ = a by omega, ← Nat.add_mul]
    apply Nat.mul_le_mul_right
    rcases ha with rfl | rfl <;> decide

section Lists
variable [DecidableEq W]

/-- Over each base in `s`, list subsets of its menu of size strictly below `k`.
A prescribed point, when needed, is inserted by `pack`. -/
private def lists (s : Finset W) (menu : W → Finset W) (k : ℕ)
    (pack : W → Finset W → W × Finset W) : Finset (W × Finset W) :=
  s.biUnion fun y =>
    ((range k).biUnion fun j => powersetCard j (menu y)).image (pack y)

private theorem mem_lists {s : Finset W} {menu : W → Finset W} {k : ℕ}
    {pack : W → Finset W → W × Finset W} {y : W} {T : Finset W}
    (hy : y ∈ s) (hT : T ⊆ menu y) (hsize : T.card < k) :
    pack y T ∈ lists s menu k pack := by
  exact mem_biUnion.mpr ⟨y, hy, mem_image.mpr ⟨T, mem_biUnion.mpr
    ⟨T.card, mem_range.mpr hsize, mem_powersetCard.mpr ⟨hT, rfl⟩⟩, rfl⟩⟩

private theorem card_lists {s : Finset W} {menu : W → Finset W} {k n d : ℕ}
    {pack : W → Finset W → W × Finset W} (hs : s.card ≤ n)
    (hmenu : ∀ y ∈ s, (menu y).card ≤ d) :
    (lists s menu k pack).card ≤ n * (∑ j ∈ range k, d.choose j) := by
  unfold lists
  refine le_trans ?_ (Nat.mul_le_mul_right _ hs)
  apply card_biUnion_le_card_mul
  intro y hy
  refine card_image_le.trans (card_biUnion_le.trans ?_)
  apply sum_le_sum
  intro j _
  rw [card_powersetCard]
  exact Nat.choose_le_choose j (hmenu y hy)

end Lists

/-- Turn a finite list of candidate pairs into the exact masked neighborhood. -/
private theorem restrict_lists {H : SimpleGraph W} {a b : ℕ} {p : Mask H a}
    (s : Finset (W × Finset W)) (hs : s.card ≤ b)
    (hc : ∀ q, (maskGraph H a).Adj p q → q.1 ∈ s) :
    ∃ t : Finset (Mask H a), (∀ q, q ∈ t ↔ (maskGraph H a).Adj p q) ∧ t.card ≤ b := by
  classical
  let t : Finset (Mask H a) :=
    s.subtype (fun r : W × Finset W => r.2.card ≤ a ∧ ∀ y ∈ r.2, H.Adj r.1 y)
  refine ⟨t.filter ((maskGraph H a).Adj p), ?_, (card_filter_le _ _).trans ?_⟩
  · intro q
    rw [mem_filter]
    exact ⟨And.right, fun h => ⟨mem_subtype.mpr (hc q h), h⟩⟩
  · unfold t Mask
    rw [card_subtype]
    exact (card_filter_le _ _).trans hs

/-- The precise degree estimate for the mask graph. -/
theorem maskBound {H : SimpleGraph W} {D a : ℕ} (h : Bounded H D) :
    Bounded (maskGraph H a) (budget D a) := by
  classical
  let N : W → Finset W := fun x => Classical.choose (h x)
  have hN (x y : W) : y ∈ N x ↔ H.Adj x y := (Classical.choose_spec (h x)).1 y
  have hD (x : W) : (N x).card ≤ D := (Classical.choose_spec (h x)).2
  have subset (p : Mask H a) : p.1.2 ⊆ N p.1.1 :=
    fun y hy => (hN _ _).mpr (p.2.2 y hy)
  intro p
  by_cases h0 : D = 0
  · refine ⟨∅, ?_, by simp⟩
    intro q
    refine ⟨fun hq => (notMem_empty _ hq).elim, fun hq => ?_⟩
    have hmem : q.1.1 ∈ N p.1.1 :=
      hq.elim (fun hp => subset p hp) (fun hq' => (hN _ _).mpr (q.2.2 _ hq').symm)
    exact ((card_pos.mpr ⟨_, hmem⟩).not_ge ((hD _).trans h0.le)).elim
  rw [budget, ite_eq_right h0]
  let outgoing := lists p.1.2 N (a + 1) Prod.mk
  let incoming := lists (N p.1.1) (fun y => (N y).erase p.1.1) a
    (fun y T => (y, insert p.1.1 T))
  refine restrict_lists (outgoing ∪ incoming)
    ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_)) ?_
  · exact card_lists p.2.1 (fun y _ => hD y)
  · apply card_lists (hD _)
    intro y hy
    have hxy := (hN y p.1.1).mpr ((hN _ _).mp hy).symm
    rw [card_erase_of_mem hxy]
    exact Nat.sub_le_sub_right (hD y) 1
  · intro q hq
    apply mem_union.mpr
    rcases hq with hout | hin
    · left
      exact mem_lists hout (subset q) (Nat.lt_succ_of_le q.2.1)
    · right
      have hm : q.1.1 ∈ N p.1.1 := (hN _ _).mpr (q.2.2 _ hin).symm
      have small : (q.1.2.erase p.1.1).card < a :=
        (card_erase_lt_of_mem hin).trans_le q.2.1
      have hq' : (q.1.1, insert p.1.1 (q.1.2.erase p.1.1)) ∈ incoming :=
        mem_lists hm (erase_subset_erase _ (subset q)) small
      rw [insert_erase hin] at hq'
      exact hq'

end PlanarHost
