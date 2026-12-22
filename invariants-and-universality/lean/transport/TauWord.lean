/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-TauCeti.
Authors: The Tau Ceti contributors
This private Lean 4.35 backport extracts selected lemmas from TauCetiProject/TauCeti
at 205ff033d96894445680797044cd2d741c4fcc4e. See PORTING.md for changes.
-/
module
public import Mathlib.Topology.MetricSpace.PiNat
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Data.List.OfFn

@[expose] public section

open Set Function Topology

namespace PiNat

variable {α : Type*}

/-- The stock-pin version uses the literal finite prefix and shifted tail,
without importing newer Stream' syntax. -/
def prependWord (w : List α) (x : ℕ → α) : ℕ → α :=
  fun n => if h : n < w.length then w[n] else x (n-w.length)

variable {w v : List α} {x y : ℕ → α} {n : ℕ}

theorem prependWord_apply_of_lt (h : n < w.length) : prependWord w x n = w[n] :=
  dite_eq_left h

theorem prependWord_apply_of_le (h : w.length ≤ n) : prependWord w x n = x (n - w.length) :=
  dite_eq_right (not_lt_of_ge h)

@[simp] theorem prependWord_apply_length_add (w : List α) (x : ℕ → α) (n : ℕ) :
    prependWord w x (w.length + n) = x n := by
  rw [prependWord_apply_of_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

@[simp] theorem prependWord_apply_length (w : List α) (x : ℕ → α) :
    prependWord w x w.length = x 0 := by simpa using prependWord_apply_length_add w x 0

@[simp] theorem prependWord_append (v w : List α) (x : ℕ → α) :
    prependWord (v ++ w) x = prependWord v (prependWord w x) := by
  funext n
  by_cases hv : n < v.length
  · rw [prependWord_apply_of_lt hv, prependWord_apply_of_lt (by simp; omega),
      List.getElem_append_left hv]
  · have h := Nat.le_of_not_gt hv
    rw [prependWord_apply_of_le h]
    by_cases hw : n < (v ++ w).length
    · have hw' : n-v.length < w.length := by simp only [List.length_append] at hw; omega
      rw [prependWord_apply_of_lt hw, prependWord_apply_of_lt hw',
        List.getElem_append_right h]
    · rw [prependWord_apply_of_le (Nat.le_of_not_gt hw),
        prependWord_apply_of_le (by simp only [List.length_append] at hw; omega)]
      rw [List.length_append, Nat.sub_sub]

/-- A point is recovered from its first `w.length` coordinates, here given by the word `w`, and
its remaining coordinates. -/
theorem prependWord_eq_self (hy : ∀ i (h : i < w.length), y i = w[i]) :
    prependWord w (fun n => y (w.length + n)) = y := by
  ext n
  rcases lt_or_ge n w.length with h | h
  · rw [prependWord_apply_of_lt h, hy n h]
  · rw [prependWord_apply_of_le h, Nat.add_sub_cancel' h]

/-! ### Word cylinders -/

/-- The cylinder of the word `w`: the set of points of `ℕ → α` that start with the letters of `w`,
as the range of `prependWord w`. -/
def wordCylinder (w : List α) : Set (ℕ → α) :=
  range (prependWord w)

@[simp]
theorem range_prependWord (w : List α) : range (prependWord w) = wordCylinder w := (rfl)

@[simp]
theorem prependWord_mem_wordCylinder (w : List α) (x : ℕ → α) :
    prependWord w x ∈ wordCylinder w :=
  mem_range_self x

/-- A point lies in the cylinder of `w` iff its first `w.length` coordinates are the letters of
`w`, in order. -/
theorem mem_wordCylinder_iff : y ∈ wordCylinder w ↔ ∀ i (h : i < w.length), y i = w[i] := by
  refine ⟨?_, fun hy => ⟨_, prependWord_eq_self hy⟩⟩
  rintro ⟨x, rfl⟩ i hi
  exact prependWord_apply_of_lt hi

@[simp]
theorem wordCylinder_nil : wordCylinder ([] : List α) = univ := by
  simp [eq_univ_iff_forall, mem_wordCylinder_iff]

/-- Over a nonempty alphabet, every word cylinder is nonempty. -/
theorem wordCylinder_nonempty [Nonempty α] (w : List α) : (wordCylinder w).Nonempty :=
  ⟨_, prependWord_mem_wordCylinder w fun _ => Classical.arbitrary α⟩

/-- A longer word has a smaller cylinder. -/
theorem _root_.List.IsPrefix.wordCylinder_subset (h : v <+: w) :
    wordCylinder w ⊆ wordCylinder v := by
  obtain ⟨u, rfl⟩ := h
  rintro _ ⟨x, rfl⟩
  rw [prependWord_append]
  exact prependWord_mem_wordCylinder v _

/-- If `y` starts with both words `v` and `w`, then one of them is a prefix of the other. -/
theorem prefix_or_prefix_of_mem_wordCylinder (hv : y ∈ wordCylinder v)
    (hw : y ∈ wordCylinder w) : v <+: w ∨ w <+: v := by
  rw [mem_wordCylinder_iff] at hv hw
  wlog hvw : v.length ≤ w.length generalizing v w
  · exact (this hw hv (le_of_not_ge hvw)).symm
  refine .inl (List.prefix_iff_eq_take.2 (List.ext_getElem (by simpa using hvw) fun i hi _ => ?_))
  rw [List.getElem_take, ← hv i hi, ← hw i (by omega)]

/-- The points that start with `w` are those of the Mathlib cylinder of length `w.length` around
any one of them. -/
theorem cylinder_eq_wordCylinder (hy : y ∈ wordCylinder w) : cylinder y w.length = wordCylinder w :=
  by
  ext z
  rw [mem_cylinder_iff, mem_wordCylinder_iff]
  rw [mem_wordCylinder_iff] at hy
  exact ⟨fun h i hi => (h i hi).trans (hy i hi), fun h i hi => (h i hi).trans (hy i hi).symm⟩

@[simp]
theorem cylinder_prependWord_length (w : List α) (x : ℕ → α) :
    cylinder (prependWord w x) w.length = wordCylinder w :=
  cylinder_eq_wordCylinder (prependWord_mem_wordCylinder w x)

/-- Mathlib's `res x n` lists the first `n` coordinates of `x` newest first, so its reverse is the
word of the first `n` coordinates of `x`, read left to right. -/
theorem reverse_res (x : ℕ → α) (n : ℕ) : (res x n).reverse = List.ofFn fun i : Fin n => x i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ']
    simp [res_succ, ih]

/-- The cylinder of the first `n` letters of `x`, read left to right, is Mathlib's cylinder of
length `n` around `x`. -/
@[simp]
theorem wordCylinder_reverse_res (x : ℕ → α) (n : ℕ) :
    wordCylinder (res x n).reverse = cylinder x n := by
  have hx : x ∈ wordCylinder (res x n).reverse :=
    mem_wordCylinder_iff.2 fun i hi => by simp [reverse_res]
  rw [← cylinder_eq_wordCylinder hx, List.length_reverse, res_length]
/-- Over a discrete alphabet, every word cylinder is open in the product topology. -/
theorem isOpen_wordCylinder [TopologicalSpace α] [DiscreteTopology α] (w : List α) :
    IsOpen (wordCylinder w) :=
  isOpen_iff_mem_nhds.2 fun y hy => by
    rw [← cylinder_eq_wordCylinder hy]
    exact (isOpen_cylinder _ y _).mem_nhds (self_mem_cylinder y _)
/-! ### Refinement inside neighbourhoods and dense open sets -/

/-- Over a discrete alphabet, every neighbourhood `s` of a point `x` of the cylinder of a word `w`
contains the cylinder of some extension `w ++ a` of `w` that still contains `x`. -/
theorem exists_wordCylinder_append_subset_of_mem_nhds [TopologicalSpace α] [DiscreteTopology α]
    {s : Set (ℕ → α)} (hs : s ∈ 𝓝 x) (hw : x ∈ wordCylinder w) :
    ∃ a, x ∈ wordCylinder (w ++ a) ∧ wordCylinder (w ++ a) ⊆ s := by
  obtain ⟨_, ⟨x', n, rfl⟩, hx, hxs⟩ := (isTopologicalBasis_cylinders _).mem_nhds_iff.1 hs
  have hxL : x ∈ wordCylinder (res x (w.length + n)).reverse := by
    rw [wordCylinder_reverse_res]
    exact self_mem_cylinder x _
  have hpre : w <+: (res x (w.length + n)).reverse := by
    refine (prefix_or_prefix_of_mem_wordCylinder hw hxL).elim id fun h => ?_
    rw [h.eq_of_length_le (by simp)]
  obtain ⟨a, ha⟩ := hpre
  refine ⟨a, ha ▸ hxL, ?_⟩
  rw [ha, wordCylinder_reverse_res]
  refine (cylinder_anti x (Nat.le_add_left n _)).trans ?_
  rwa [mem_cylinder_iff_eq.1 hx]

/-- Over a discrete alphabet, every neighbourhood of a point `x` contains the cylinder of a word
that contains `x`. -/
theorem exists_wordCylinder_subset_of_mem_nhds [TopologicalSpace α] [DiscreteTopology α]
    {s : Set (ℕ → α)} (hs : s ∈ 𝓝 x) : ∃ w, x ∈ wordCylinder w ∧ wordCylinder w ⊆ s := by
  simpa using exists_wordCylinder_append_subset_of_mem_nhds hs (w := [])
    (by simp [wordCylinder_nil])

/-- **Miller's Lemma 12.** Inside a dense open set `D` of pairs of points of `ℕ → α`, over a
discrete alphabet, every pair of words `(p, q)` extends to a pair of words
`(p ++ a, q ++ b)` whose product of cylinders lies in `D`. -/
theorem exists_prependWord_append_mem_of_dense [TopologicalSpace α] [DiscreteTopology α]
    {D : Set ((ℕ → α) × (ℕ → α))} (hDo : IsOpen D) (hDd : Dense D) (p q : List α) :
    ∃ a b : List α, ∀ y z, (prependWord (p ++ a) y, prependWord (q ++ b) z) ∈ D := by
  -- Over an empty alphabet there are no points, and any words will do.
  cases isEmpty_or_nonempty α
  · exact ⟨[], [], fun y => isEmptyElim (y 0)⟩
  -- A point of `D` in the product of the cylinders of `p` and `q`, and a product of
  -- neighbourhoods of it inside `D`.
  obtain ⟨⟨y₀, z₀⟩, ⟨hy₀, hz₀⟩, hD⟩ := hDd.inter_open_nonempty _
    ((isOpen_wordCylinder p).prod (isOpen_wordCylinder q))
    ((wordCylinder_nonempty p).prod (wordCylinder_nonempty q))
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 (hDo.mem_nhds hD)
  obtain ⟨a, -, ha⟩ := exists_wordCylinder_append_subset_of_mem_nhds hu hy₀
  obtain ⟨b, -, hb⟩ := exists_wordCylinder_append_subset_of_mem_nhds hv hz₀
  exact ⟨a, b, fun y z => huv ⟨ha (prependWord_mem_wordCylinder _ y),
    hb (prependWord_mem_wordCylinder _ z)⟩⟩

/-- **Miller's Lemma 12** for finitely many pairs of words at once: inside a dense open set `D` of
pairs of points of `ℕ → α`, over a discrete alphabet, a single pair of words `(a, b)` puts the
product of the cylinders of `p ++ a` and `q ++ b` inside `D` for every pair `(p, q)` of a finite
set `S`. -/
theorem exists_forall_prependWord_append_mem_of_dense [TopologicalSpace α] [DiscreteTopology α]
    {D : Set ((ℕ → α) × (ℕ → α))} (hDo : IsOpen D) (hDd : Dense D) {S : Set (List α × List α)}
    (hS : S.Finite) :
    ∃ a b : List α, ∀ r ∈ S, ∀ y z,
      (prependWord (r.1 ++ a) y, prependWord (r.2 ++ b) z) ∈ D := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨[], [], by simp⟩
  | @insert r S _ _ ih =>
    obtain ⟨a, b, hab⟩ := ih
    obtain ⟨a', b', hr⟩ := exists_prependWord_append_mem_of_dense hDo hDd (r.1 ++ a) (r.2 ++ b)
    refine ⟨a ++ a', b ++ b', ?_⟩
    rintro r' (rfl | hr') y z
    · simpa using hr y z
    · simpa using hab r' hr' (prependWord a' y) (prependWord b' z)

end PiNat
end

