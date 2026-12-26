import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A quantitative Ring Lemma for finite complete rings of tangent disks.
The graph of consecutive contacts may contain extra edges. It suffices that
it is connected and stays connected after removing any one petal. -/

noncomputable section
namespace PlanarHost

universe u
variable {I : Type u}

/-- The center is in the convex hull of the petal centers, expressed using
closed half-planes. Consecutive tangent petals give a spanning cycle in T,
hence the last two connectivity properties. No radius comparison is assumed. -/
structure CompleteRing (T : SimpleGraph I) (x y r : I → ℝ) (cx cy R : ℝ) : Prop where
  center_pos : 0 < R
  pos : ∀ i, 0 < r i
  tangent : ∀ i, (R + r i)^2 = (x i - cx)^2 + (y i - cy)^2
  apart : ∀ i j, i ≠ j → (r i + r j)^2 ≤ (x i - x j)^2 + (y i - y j)^2
  contact : ∀ i j, T.Adj i j → (r i + r j)^2 = (x i - x j)^2 + (y i - y j)^2
  surround : ∀ u v : ℝ, ∃ i, u * (x i - cx) + v * (y i - cy) ≤ 0
  connected : T.Preconnected
  remove : ∀ z : I, (T.induce {z}ᶜ).Preconnected

namespace RingProof

def threshold : ℕ → ℝ
  | 0 => 1 / 4
  | n + 1 => (threshold n)^2 / 4

theorem threshold_pos (n : ℕ) : 0 < threshold n := by
  induction n with
  | zero => norm_num [threshold]
  | succ n ih => rw [threshold]; positivity

theorem threshold_le (n : ℕ) : threshold n ≤ 1 / 4 := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [threshold]
    nlinarith [threshold_pos n]

theorem threshold_step (n : ℕ) : threshold (n + 1) ≤ threshold n := by
  rw [threshold]
  nlinarith [threshold_pos n, threshold_le n]

/-- The squared Euclidean distance between two directions. -/
def chord (p q : I → ℝ) (i j : I) : ℝ := (p i - p j)^2 + (q i - q j)^2

theorem chord_le (p q : I → ℝ) (i j k : I) :
    chord p q i k ≤ 2 * chord p q i j + 2 * chord p q k j := by
  unfold chord
  nlinarith only [sq_nonneg (p i - 2 * p j + p k), sq_nonneg (q i - 2 * q j + q k)]

theorem chord_self (p q : I → ℝ) (i : I) : chord p q i i = 0 := by
  simp [chord]

theorem chord_comm (p q : I → ℝ) (i j : I) : chord p q i j = chord p q j i := by
  unfold chord
  ring

/-- In a connected graph every separating predicate has an edge crossing it. -/
theorem crossing {T : SimpleGraph I} (ht : T.Preconnected) {a b : I}
    (P : I → Prop) (ha : P a) (hb : ¬ P b) :
    ∃ i j, P i ∧ ¬ P j ∧ T.Adj i j := by
  have h := (SimpleGraph.reachable_iff_reflTransGen _ _).mp (ht a b)
  induction h with
  | refl => exact (hb ha).elim
  | @tail i j _ h ih =>
    by_cases hi : P i
    · exact ⟨i, j, hi, hb, h⟩
    · exact ih hi

variable {T : SimpleGraph I} {p q t : I → ℝ}

/-- For a petal of radius r touching a central disk of radius R, t = r/(R+r).
The chord identity gives equality for contacts and an inequality otherwise. -/
structure Directions (T : SimpleGraph I) (p q t : I → ℝ) : Prop where
  pos : ∀ i, 0 < t i
  le : ∀ i, t i ≤ 1
  apart : ∀ i j, i ≠ j → 4 * t i * t j ≤ chord p q i j
  contact : ∀ i j, T.Adj i j → chord p q i j = 4 * t i * t j
  spread : ∀ i, ∃ j, 2 ≤ chord p q i j
  connected : T.Preconnected
  remove : ∀ z : I, (T.induce {z}ᶜ).Preconnected

theorem Directions.next {i j a : I} {e : ℝ} (h : Directions T p q t) (hij : T.Adj i j)
    (ht : t i ≤ e^2) (hn : chord p q i a ≤ e^2) : chord p q j a ≤ 10 * e^2 := by
  have hj := mul_le_mul_of_nonneg_left (h.le j) (by linarith [h.pos i] : 0 ≤ 4 * t i)
  have htri := chord_le p q j i a
  rw [chord_comm p q j i, chord_comm p q a i, h.contact i j hij] at htri
  linarith

/-- Every cluster of small, nearby petals has a new petal which stays
small and nearby at the next scale. Find one boundary contact, remove its
outer endpoint and find a second one. The two outer endpoints are close to
one another, so disjoint interiors force at least one to be small. -/
theorem Directions.grow (h : Directions T p q t) (n : ℕ) (a : I) (s : Finset I) (ha : a ∈ s)
    (hs : ∀ i ∈ s, t i ≤ (threshold (n+1))^2 ∧ chord p q i a ≤ (threshold (n+1))^2) :
    ∃ j ∉ s, t j ≤ (threshold n)^2 ∧ chord p q j a ≤ (threshold n)^2 := by
  obtain ⟨b, hb⟩ := h.spread a
  rw [chord_comm] at hb
  let e := threshold (n + 1)
  have he : 10 * e^2 < 2 := by
    unfold e
    nlinarith [threshold_pos (n+1), threshold_le (n+1)]
  have hbs : b ∉ s := by
    intro hbs
    have hb' : chord p q b a ≤ e^2 := (hs b hbs).2
    linarith
  obtain ⟨i,j,hi,hj,hij⟩ := crossing h.connected (· ∈ s) ha hbs
  have hj' : chord p q j a ≤ 10 * e^2 := h.next hij (hs i hi).1 (hs i hi).2
  have ha' : a ≠ j := by rintro rfl; contradiction
  have hb' : b ≠ j := by rintro rfl; linarith
  let A : ↥({j}ᶜ : Set I) := ⟨a, ha'⟩
  let B : ↥({j}ᶜ : Set I) := ⟨b, hb'⟩
  obtain ⟨k,l,hk,hl,hkl⟩ := crossing (h.remove j) (a := A) (b := B) (fun z => z.val ∈ s) ha hbs
  have hl' : chord p q l a ≤ 10 * e^2 :=
    h.next (i := k.val) (j := l.val) hkl (hs k hk).1 (hs k hk).2
  have bound : 10 * e^2 ≤ (threshold n)^2 := by
    have he' : (threshold n)^2 = 4 * e := by unfold e; rw [threshold]; ring
    rw [he']
    unfold e
    nlinarith [threshold_pos (n+1), threshold_le (n+1)]
  by_cases hjt : t j ≤ (threshold n)^2
  · exact ⟨j, hj, hjt, hj'.trans bound⟩
  refine ⟨l, hl, ?_, hl'.trans bound⟩
  by_contra! hlt
  have ht := mul_lt_mul_of_pos_left (lt_of_not_ge hjt) (h.pos l)
  have ht' := mul_lt_mul_of_pos_right hlt (pow_pos (threshold_pos n) 2)
  have hclose : chord p q l j ≤ 40 * e^2 := by
    linarith only [chord_le p q l a j, hj', hl']
  have hlne : l.val ≠ j := l.property
  have he' : 40 * e^2 ≤ 4 * (threshold n)^2 * (threshold n)^2 := by
    unfold e
    rw [threshold]
    nlinarith only [sq_nonneg ((threshold n)^2)]
  linarith only [ht, ht', hclose, he', h.apart l j hlne]

theorem Directions.lower [Finite I] (h : Directions T p q t) (a : I) (n : ℕ)
    (s : Finset I) (ha : a ∈ s) (hn : Nat.card I ≤ s.card + n)
    (hs : ∀ i ∈ s, t i ≤ (threshold n)^2 ∧ chord p q i a ≤ (threshold n)^2) :
    False := by
  classical
  let := Fintype.ofFinite I
  induction n generalizing s with
  | zero =>
    have hfull : s = Finset.univ := by
      rw [Nat.card_eq_fintype_card, Nat.add_zero] at hn
      exact Finset.eq_of_subset_of_card_le (Finset.subset_univ s) (by simpa using hn)
    obtain ⟨b, hb⟩ := h.spread a
    rw [chord_comm] at hb
    have hba := (hs b (by rw [hfull]; simp)).2
    rw [threshold] at hba
    linarith
  | succ n ih =>
    obtain ⟨j, hj, ht, hc⟩ := h.grow n a s ha hs
    refine ih (insert j s) (Finset.mem_insert_of_mem ha) ?_ ?_
    · rw [Finset.card_insert_of_notMem hj]
      omega
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact ⟨ht, hc⟩
    have hle := pow_le_pow_left₀ (threshold_pos (n+1)).le (threshold_step n) 2
    exact ⟨(hs i hi).1.trans hle, (hs i hi).2.trans hle⟩

theorem Directions.small_impossible [Finite I] (h : Directions T p q t) {d : ℕ}
    (hd : Nat.card I ≤ d) (a : I) : (threshold d)^2 < t a := by
  classical
  by_contra! ha
  refine h.lower a d {a} (by simp) (hd.trans (Nat.le_add_left _ _)) ?_
  intro i hi
  have := Finset.mem_singleton.mp hi
  subst i
  exact ⟨ha, (chord_self p q a).trans_le (sq_nonneg _)⟩

end RingProof

open RingProof

/-- A coarse uniform Ring Lemma constant, depending only on the upper bound
for the number of petals. -/
def ringConstant (d : ℕ) : ℝ := 1 / (threshold d)^2

theorem one_le_ringConstant (d : ℕ) : 1 ≤ ringConstant d := by
  rw [ringConstant, le_div_iff₀ (pow_pos (threshold_pos d) 2)]
  nlinarith [threshold_le d, threshold_pos d]

variable {T : SimpleGraph I} {x y r : I → ℝ} {cx cy R : ℝ}

/-- Derive the normalized chord inequalities directly from disk tangencies. -/
theorem CompleteRing.directions (h : CompleteRing T x y r cx cy R) :
    Directions T (fun i => (x i - cx) / (R + r i)) (fun i => (y i - cy) / (R + r i))
      (fun i => r i / (R + r i)) := by
  let p (i : I) := (x i - cx) / (R + r i)
  let q (i : I) := (y i - cy) / (R + r i)
  let t (i : I) := r i / (R + r i)
  have hpos (i : I) : 0 < R + r i := add_pos h.center_pos (h.pos i)
  have hunit (i : I) : (p i)^2 + (q i)^2 = 1 := by
    unfold p q
    rw [div_pow, div_pow, ← add_div, ← h.tangent, div_self (pow_pos (hpos i) 2).ne']
  have hp (i : I) : x i - cx = (R + r i) * p i := (mul_div_cancel₀ _ (hpos i).ne').symm
  have hq (i : I) : y i - cy = (R + r i) * q i := (mul_div_cancel₀ _ (hpos i).ne').symm
  have ht (i : I) : (R + r i) * t i = r i := mul_div_cancel₀ _ (hpos i).ne'
  have identity (i j : I) :
      (R + r i) * (R + r j) * (chord p q i j - 4 * t i * t j) =
      (x i - x j)^2 + (y i - y j)^2 - (r i + r j)^2 := by
    rw [show x i - x j = (x i - cx) - (x j - cx) by ring,
      show y i - y j = (y i - cy) - (y j - cy) by ring, hp, hp, hq, hq]
    unfold chord
    linear_combination
      ((R + r i) * (R + r j) - (R + r i)^2) * hunit i +
      ((R + r i) * (R + r j) - (R + r j)^2) * hunit j -
      4 * (R + r j) * t j * ht i - 4 * r i * ht j
  change Directions T p q t
  refine ⟨fun i => div_pos (h.pos i) (hpos i), ?_, ?_, ?_, ?_, h.connected, h.remove⟩
  · intro i
    exact (div_le_one (hpos i)).mpr (by linarith [h.center_pos])
  · intro i j hij
    have hi := identity i j
    have hnn := hi.ge.trans' (sub_nonneg.mpr (h.apart i j hij))
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hnn (mul_pos (hpos i) (hpos j)))
  · intro i j hij
    have hi := identity i j
    rw [h.contact i j hij, sub_self] at hi
    exact sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left (mul_pos (hpos i) (hpos j)).ne')
  · intro i
    obtain ⟨j, hj⟩ := h.surround (p i) (q i)
    rw [hp, hq] at hj
    have hd : p i * p j + q i * q j ≤ 0 := by
      apply nonpos_of_mul_nonpos_right _ (hpos j)
      linarith only [hj]
    refine ⟨j, ?_⟩
    unfold chord
    nlinarith only [hd, hunit i, hunit j]

/-- Quantitative Ring Lemma. A complete ring with at most d petals bounds
the radius of its central disk by a uniform multiple of each petal radius. -/
theorem CompleteRing.bound [Finite I] {d : ℕ} (h : CompleteRing T x y r cx cy R)
    (hd : Nat.card I ≤ d) (i : I) : R ≤ ringConstant d * r i := by
  have hi := h.directions.small_impossible hd i
  have hpos := add_pos h.center_pos (h.pos i)
  have hmul := (lt_div_iff₀ hpos).mp hi
  rw [ringConstant, div_mul_eq_mul_div, one_mul, le_div_iff₀ (pow_pos (threshold_pos d) 2)]
  linarith only [hmul, mul_pos (pow_pos (threshold_pos d) 2) (h.pos i)]

end PlanarHost
