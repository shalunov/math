module

public import PriceFieldUnion
import Mathlib.Data.Fintype.Fin

/-! The open row chains and their least right price in the weighted Hall formula. -/

public section

open scoped BigOperators Classical
open Set MeasureTheory

namespace InvariantsUniversality.Transport.FiniteObservable

variable {X Y : Type*} {W : ℕ}

/-- The integer row price of a finite chain of row sets. -/
@[expose] noncomputable def hallRowPrice (A : Fin W → Set X) (x : X) : ℕ :=
  ∑ i, if x ∈ A i then 1 else 0

theorem hallRowPrice_le (A : Fin W → Set X) (x : X) : hallRowPrice A x ≤ W := by
  calc
    _ ≤ ∑ _ : Fin W, (1 : ℕ) := Finset.sum_le_sum fun i _ => by
      by_cases h : x ∈ A i <;> simp [h]
    _ = W := by simp

private theorem indicator_count_lt (i W : ℕ) (hi : i ≤ W) :
    (∑ j : Fin W, if (j : ℕ) < i then (1 : ℕ) else 0) = i := by
  rw [Finset.sum_boole, Fin.card_filter_val_lt, min_eq_right hi]
  simp

/-- The superlevels of a nested row-price chain are its actual sets. -/
theorem mem_hallChain_iff (A : Fin W → Set X) (hA : Antitone A) (x : X) (i : Fin W) :
    x ∈ A i ↔ (i : ℕ) < hallRowPrice A x := by
  constructor
  · intro hx
    have hW : (i : ℕ) + 1 ≤ W := i.isLt
    rw [Nat.lt_iff_add_one_le, ← indicator_count_lt _ _ hW]
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : (j : ℕ) < (i : ℕ) + 1
    · have hj' : j ≤ i := Fin.le_iff_val_le_val.mpr (by omega)
      simp [hj, hA hj' hx]
    · simp only [ite_eq_right hj]
      split <;> simp
  · intro h
    by_contra hx
    have hle : hallRowPrice A x ≤ (i : ℕ) := by
      rw [← indicator_count_lt _ _ i.isLt.le]
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : (j : ℕ) < (i : ℕ)
      · rw [ite_eq_left hj]
        split <;> simp
      · have hj' : i ≤ j := Fin.le_iff_val_le_val.mpr (Nat.le_of_not_gt hj)
        have hnot : x ∉ A j := fun h' => hx (hA hj' h')
        simp [hj, hnot]
    exact (not_lt_of_ge hle) h

/-- The literal row-image term for the right price at level `j+1`. The
subtraction of the two zero-based indices is the left index in the book. -/
@[expose] def hallRightLevel (K : Fin W → Set (X × Y)) (A : Fin W → Set X)
    (j : Fin W) : Set Y :=
  ⋃ r : Fin W, if j ≤ r then
    Prod.snd '' ((A ⟨(r : ℕ) - j, (Nat.sub_le ..).trans_lt r.isLt⟩)ᶜ ×ˢ (univ : Set Y) ∩ K r)
    else ∅

/-- All right-level row images in the cut formula are compact. -/
theorem isCompact_hallRightLevel [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] (K : Fin W → Set (X × Y)) (A : Fin W → Set X)
    (hK : ∀ j, IsClosed (K j)) (hA : ∀ i, IsOpen (A i)) (j : Fin W) :
    IsCompact (hallRightLevel K A j) := by
  apply isCompact_iUnion
  intro r
  by_cases h : j ≤ r
  · rw [ite_eq_left h]
    exact ((IsClosed.prod (hA _).isClosed_compl isClosed_univ).inter (hK r)).isCompact.image continuous_snd
  · rw [ite_eq_right h]
    exact isCompact_empty

/-- Least nonnegative integer right price for a fixed row price. -/
@[expose] noncomputable def hallRightPrice (w : X × Y → ℕ) (A : Fin W → Set X) (y : Y) : ℕ :=
  ⨆ x : X, w (x,y) - hallRowPrice A x

private theorem hallRightPrice_bdd (w : X × Y → ℕ) (A : Fin W → Set X)
    (hw : ∀ z, w z ≤ W) (y : Y) :
    BddAbove (range fun x : X => w (x,y) - hallRowPrice A x) :=
  ⟨W, by rintro _ ⟨x, rfl⟩; exact (Nat.sub_le ..).trans (hw (x,y))⟩

theorem hallRightPrice_le [Nonempty X] (w : X × Y → ℕ) (A : Fin W → Set X)
    (hw : ∀ z, w z ≤ W) (y : Y) : hallRightPrice w A y ≤ W :=
  ciSup_le fun x => (Nat.sub_le ..).trans (hw (x,y))

theorem hallRightPrice_cover (w : X × Y → ℕ) (A : Fin W → Set X)
    (hw : ∀ z, w z ≤ W) (x : X) (y : Y) :
    w (x,y) ≤ hallRowPrice A x + hallRightPrice w A y := by
  have h : w (x,y) - hallRowPrice A x ≤ hallRightPrice w A y :=
    le_ciSup (hallRightPrice_bdd w A hw y) x
  omega

theorem hallRightPrice_le_of_cover [Nonempty X] (w : X × Y → ℕ) (A : Fin W → Set X)
    (g : Y → ℕ) (h : ∀ x y, w (x,y) ≤ hallRowPrice A x + g y) (y : Y) :
    hallRightPrice w A y ≤ g y :=
  ciSup_le fun x => by have := h x y; omega

/-- Eliminating the right price gives exactly the printed target-side union
of compact images. This uses pointwise coverage, not an a.e. relation. -/
theorem mem_hallRightLevel_iff [Nonempty X] (w : X × Y → ℕ) (K : Fin W → Set (X × Y))
    (A : Fin W → Set X) (hw : ∀ z, w z ≤ W) (hA : Antitone A)
    (hK : ∀ j z, z ∈ K j ↔ (j : ℕ) < w z) (j : Fin W) (y : Y) :
    y ∈ hallRightLevel K A j ↔ (j : ℕ) < hallRightPrice w A y := by
  have hex : (j : ℕ) < hallRightPrice w A y ↔
      ∃ x : X, (j : ℕ) < w (x,y) - hallRowPrice A x := by
    constructor
    · intro hj
      by_contra h
      have hpoint (x : X) : w (x,y) - hallRowPrice A x ≤ (j : ℕ) :=
        not_lt.mp fun hx => h ⟨x,hx⟩
      exact not_lt_of_ge (ciSup_le hpoint) hj
    · rintro ⟨x, hx⟩
      exact hx.trans_le (le_ciSup (hallRightPrice_bdd w A hw y) x)
  rw [hex]
  constructor
  · intro hy
    obtain ⟨r, hr⟩ := mem_iUnion.mp hy
    by_cases h : j ≤ r
    · rw [ite_eq_left h] at hr
      obtain ⟨⟨x, y'⟩, ⟨⟨hx, _⟩, hk⟩, rfl⟩ := hr
      have hi : hallRowPrice A x ≤ (r : ℕ)-j :=
        Nat.le_of_not_gt (fun hlt => hx ((mem_hallChain_iff A hA _ _).2 hlt))
      have hwr := (hK r (x,y')).1 hk
      have hjr : (j : ℕ) ≤ (r : ℕ) := h
      exact ⟨x, by change (j : ℕ) < w (x,y') - hallRowPrice A x; omega⟩
    · simp [h] at hr
  · rintro ⟨x, hx⟩
    have hW := hw (x,y)
    let r : Fin W := ⟨(j : ℕ) + hallRowPrice A x, by omega⟩
    have hr : j ≤ r := by change (j : ℕ) ≤ (j : ℕ) + hallRowPrice A x; omega
    apply mem_iUnion.mpr
    refine ⟨r, ?_⟩
    rw [ite_eq_left hr]
    refine ⟨(x,y), ⟨⟨?_, trivial⟩, (hK r (x,y)).2 ?_⟩, rfl⟩
    · intro hm
      have hlt := (mem_hallChain_iff A hA _ _).1 hm
      change (j : ℕ) + hallRowPrice A x - j < hallRowPrice A x at hlt
      omega
    · change (j : ℕ) + hallRowPrice A x < w (x,y)
      omega

end InvariantsUniversality.Transport.FiniteObservable

