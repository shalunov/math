module

public import Threshold

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

public section
open scoped BigOperators Classical

namespace InvariantsUniversality.Transport.ThresholdRounding

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- The real nonnegative box does not lose dual value for nonnegative integer rewards
bounded by W, provided the budget totals agree. Only this normalization step needs
nonnegative budgets. -/
theorem exists_normalized_cover_le [Nonempty X]
    (a : X → ℝ) (b : Y → ℝ) (w : X → Y → ℤ) (W : ℕ) (f : X → ℝ) (g : Y → ℝ)
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ y, 0 ≤ b y) (hab : (∑ x, a x) = ∑ y, b y)
    (hw : ∀ x y, 0 ≤ w x y ∧ w x y ≤ (W : ℤ))
    (hcover : ∀ x y, (w x y : ℝ) ≤ f x + g y) :
    ∃ F G, (∀ x, 0 ≤ F x ∧ F x ≤ (W : ℝ)) ∧ (∀ y, 0 ≤ G y ∧ G y ≤ (W : ℝ)) ∧
      (∀ x y, (w x y : ℝ) ≤ F x + G y) ∧ priceCost a b F G ≤ priceCost a b f g := by
  classical
  have hne : (Finset.univ : Finset X).Nonempty := Finset.univ_nonempty
  obtain ⟨x₀, _, hmin⟩ := (Finset.univ : Finset X).exists_min_image f hne
  let δ : ℝ := f x₀
  let F₀ : X → ℝ := fun x => f x - δ
  let G₀ : Y → ℝ := fun y => g y + δ
  have hF (x : X) : 0 ≤ F₀ x := sub_nonneg.mpr (hmin x (Finset.mem_univ _))
  have hG (y : Y) : 0 ≤ G₀ y := by
    have hn : (0 : ℝ) ≤ (w x₀ y : ℝ) := by exact_mod_cast (hw x₀ y).1
    dsimp [G₀, δ]
    linarith [hcover x₀ y]
  have hW : (0 : ℝ) ≤ (W : ℝ) := Nat.cast_nonneg _
  let F : X → ℝ := fun x => min (W : ℝ) (F₀ x)
  let G : Y → ℝ := fun y => min (W : ℝ) (G₀ y)
  refine ⟨F, G, fun x => ⟨le_min hW (hF x), min_le_left _ _⟩,
    fun y => ⟨le_min hW (hG y), min_le_left _ _⟩, ?_, ?_⟩
  · intro x y
    have hupper : (w x y : ℝ) ≤ (W : ℝ) := by exact_mod_cast (hw x y).2
    have hsum : (w x y : ℝ) ≤ F₀ x + G₀ y := by
      dsimp [F₀, G₀]
      linarith [hcover x y]
    change (w x y : ℝ) ≤ min (W : ℝ) (F₀ x) + min (W : ℝ) (G₀ y)
    rcases le_total (W : ℝ) (F₀ x) with hf | hf
    · rw [min_eq_left hf]
      linarith [le_min hW (hG y)]
    · rcases le_total (W : ℝ) (G₀ y) with hg | hg
      · rw [min_eq_left hg]
        linarith [le_min hW (hF x)]
      · simpa only [min_eq_right hf, min_eq_right hg] using hsum
  · calc
      priceCost a b F G ≤ priceCost a b F₀ G₀ :=
        add_le_add
          (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (min_le_right _ _) (ha x))
          (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (min_le_right _ _) (hb y))
      _ = priceCost a b f g := by
        unfold priceCost F₀ G₀
        simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        rw [← Finset.sum_mul, ← Finset.sum_mul, hab]
        ring

/-- From real approximate duality to an attained bounded integer price. The exact
asserted hypotheses are a weak-dual lower bound and arbitrarily good real covers
in the box. They are supplied by a real finite transport theorem, not by rounding. -/
theorem exists_integer_optimum_of_approx (a : X → ℝ) (b : Y → ℝ) (w : X → Y → ℤ)
    (W : ℕ) (v : ℝ)
    (hLower : ∀ (f : X → ℝ) (g : Y → ℝ),
      (∀ x y, (w x y : ℝ) ≤ f x + g y) → v ≤ priceCost a b f g)
    (hApprox : ∀ ε : ℝ, 0 < ε → ∃ (f : X → ℝ) (g : Y → ℝ),
      (∀ x, 0 ≤ f x ∧ f x ≤ (W : ℝ)) ∧ (∀ y, 0 ≤ g y ∧ g y ≤ (W : ℝ)) ∧
      (∀ x y, (w x y : ℝ) ≤ f x + g y) ∧ priceCost a b f g ≤ v + ε) :
    ∃ (p : X → ℤ) (q : Y → ℤ),
      (∀ x, 0 ≤ p x ∧ p x ≤ (W : ℤ)) ∧ (∀ y, 0 ≤ q y ∧ q y ≤ (W : ℤ)) ∧
      (∀ x y, w x y ≤ p x + q y) ∧
      priceCost a b (fun x => (p x : ℝ)) (fun y => (q y : ℝ)) = v := by
  classical
  let Z := (X → Fin (W + 1)) × (Y → Fin (W + 1))
  let p : Z → X → ℤ := fun z x => ((z.1 x).val : ℤ)
  let q : Z → Y → ℤ := fun z y => ((z.2 y).val : ℤ)
  let fee : Z → ℝ := fun z => priceCost a b (fun x => (p z x : ℝ)) (fun y => (q z y : ℝ))
  let S : Finset Z := Finset.univ.filter (fun z => ∀ x y, w x y ≤ p z x + q z y)
  have hBox (z : Z) :
      (∀ x, 0 ≤ p z x ∧ p z x ≤ (W : ℤ)) ∧ (∀ y, 0 ≤ q z y ∧ q z y ≤ (W : ℤ)) := by
    constructor
    · intro x
      have h := (z.1 x).isLt
      exact ⟨Int.natCast_nonneg _, by dsimp [p]; omega⟩
    · intro y
      have h := (z.2 y).isLt
      exact ⟨Int.natCast_nonneg _, by dsimp [q]; omega⟩
  have hEncoded (P : X → ℤ) (Q : Y → ℤ) (hP : ∀ x, 0 ≤ P x ∧ P x ≤ (W : ℤ))
      (hQ : ∀ y, 0 ≤ Q y ∧ Q y ≤ (W : ℤ)) (hW : ∀ x y, w x y ≤ P x + Q y) :
      ∃ z ∈ S, fee z = priceCost a b (fun x => (P x : ℝ)) (fun y => (Q y : ℝ)) := by
    let z : Z :=
      (fun x => ⟨(P x).toNat, by have h := hP x; omega⟩,
        fun y => ⟨(Q y).toNat, by have h := hQ y; omega⟩)
    have hpz (x : X) : p z x = P x := Int.toNat_of_nonneg (hP x).1
    have hqz (y : Y) : q z y = Q y := Int.toNat_of_nonneg (hQ y).1
    have hz : z ∈ S := by simpa [S, hpz, hqz] using hW
    exact ⟨z, hz, by simp only [fee, hpz, hqz]⟩
  have ht (ε : ℝ) (hε : 0 < ε) : ∃ z ∈ S, fee z ≤ v + ε := by
    obtain ⟨f, g, hf, hg, hcover, hv⟩ := hApprox ε hε
    have hf' (x : X) : 0 ≤ f x ∧ f x ≤ ((W : ℤ) : ℝ) := by exact_mod_cast hf x
    have hg' (y : Y) : 0 ≤ g y ∧ g y ≤ ((W : ℤ) : ℝ) := by exact_mod_cast hg y
    obtain ⟨P, Q, hP, hQ, hW, hPQ⟩ :=
      exists_bounded_integer_cover_le a b w (W : ℤ) f g hf' hg' hcover
    obtain ⟨z, hz, he⟩ := hEncoded P Q hP hQ hW
    exact ⟨z, hz, he.trans_le (hPQ.trans hv)⟩
  have hs : S.Nonempty := by
    obtain ⟨z, hz, _⟩ := ht 1 zero_lt_one
    exact ⟨z, hz⟩
  obtain ⟨z, hz, hmin⟩ := S.exists_min_image fee hs
  have hz' : ∀ x y, w x y ≤ p z x + q z y := by simpa [S] using hz
  have hv : v ≤ fee z := hLower _ _ (fun x y => by exact_mod_cast hz' x y)
  have he : fee z ≤ v := by
    by_contra! hgt
    obtain ⟨z', hz', hle⟩ := ht ((fee z - v) / 2) (by linarith)
    linarith [hmin z' hz']
  exact ⟨p z, q z, (hBox z).1, (hBox z).2, hz', le_antisymm he hv⟩

end InvariantsUniversality.Transport.ThresholdRounding

#print axioms InvariantsUniversality.Transport.ThresholdRounding.exists_normalized_cover_le
#print axioms InvariantsUniversality.Transport.ThresholdRounding.exists_integer_optimum_of_approx
