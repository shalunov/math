import Energy
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Clarkson's inequality for the face norm

For a fixed pair of packings, split each squared coordinate between the two
packings. Their joint energy is convex in that split. Rounding one coordinate
at a time reduces the bound to the two monochromatic choices, so no probability
space or choice of maximizing packings is needed. The two disjoint colors can
then be joined into one admissible packing by heredity.
-/

namespace InvariantsUniversality.Omission

open Finset

variable {ι : Type*} {p : ℝ} {D : Finset ι → Prop} {s t : Finset (Finset ι)}

private theorem energy_convex (hp : 2 < p) (u : Finset (Finset ι))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    {f x y : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hf : ∀ i, f i = a * x i + b * y i) :
    energy p u f ≤ a * energy p u x + b * energy p u y := by
  unfold energy
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro A _
  have hsum : ∑ i ∈ A, f i = a * ∑ i ∈ A, x i + b * ∑ i ∈ A, y i := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => hf i
  rw [hsum]
  have h := (convexOn_rpow (show 1 ≤ p / 2 by linarith)).2
    (show ∑ i ∈ A, x i ∈ Set.Ici 0 from sum_nonneg fun i _ => hx i)
    (show ∑ i ∈ A, y i ∈ Set.Ici 0 from sum_nonneg fun i _ => hy i)
    ha hb hab
  exact h

/-- Cut every admissible piece down to a single color. Repeated empty
pieces in the image contribute zero. -/
private theorem energy_cut (hD : ∀ A B, A ⊆ B → D B → D A) (hp : 2 < p)
    (hs : Admissible D s) (red : ι → Prop) [DecidablePred red] (c f : ι → ℝ)
    (hred : ∀ A ∈ s, ∀ i ∈ A, (if red i then c i else 0) = f i) :
    ∃ r, Admissible D r ∧ (∀ A ∈ r, ∀ i ∈ A, red i) ∧ energy p r c = energy p s f := by
  classical
  let cut (A : Finset ι) := A.filter red
  have hcut : cut ≤ id := fun A => filter_subset red A
  refine ⟨s.image cut, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro B hB
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hB
    exact hD _ _ (hcut A) (hs.1 _ hA)
  · rw [coe_image]
    exact hs.2.image_of_le (g := cut) hcut
  · intro B hB i hi
    obtain ⟨A, _, rfl⟩ := mem_image.mp hB
    exact (mem_filter.mp hi).2
  · unfold energy
    have hbot : (∑ i ∈ (⊥ : Finset ι), c i) ^ (p / 2) = 0 := by
      rw [bot_eq_empty, sum_empty, Real.zero_rpow (by linarith)]
    rw [sum_image_of_disjoint (g := fun A => (∑ i ∈ A, c i) ^ (p / 2)) hbot
      (hs.2.mono hcut)]
    apply sum_congr rfl
    intro A hA
    dsimp only [cut]
    rw [sum_filter, sum_congr rfl (hred A hA)]

/-- The two colors use disjoint coordinates. Their only possible common
piece is the empty one, whose energy vanishes. -/
private theorem energy_join (hp : 2 < p) (c : ι → ℝ)
    (hs : Admissible D s) (ht : Admissible D t)
    (hd : ∀ A ∈ s, ∀ B ∈ t, Disjoint A B) :
    ∃ u, Admissible D u ∧ energy p u c = energy p s c + energy p t c := by
  classical
  refine ⟨s ∪ t, ⟨?_, ?_⟩, ?_⟩
  · intro A hA
    exact (mem_union.mp hA).elim (hs.1 A) (ht.1 A)
  · rw [coe_union]
    exact hs.2.union ht.2 fun A hA B hB _ => hd A hA B hB
  · unfold energy
    rw [← sum_union_inter]
    refine (add_zero _).symm.trans (congrArg (_ + ·) ?_)
    symm
    apply sum_eq_zero
    intro A hA
    obtain ⟨ha, hb⟩ := mem_inter.mp hA
    have hA0 : A = ⊥ := disjoint_self.mp (hd _ ha _ hb)
    rw [hA0, bot_eq_empty, sum_empty, Real.zero_rpow (by linarith)]

/-- If every whole-coordinate coloring is bounded by H, the same holds for
fractional colorings. Only the coordinates of the two packings need rounding. -/
private theorem energy_round (hp : 2 < p) (s t : Finset (Finset ι)) (w : Set ι)
    (c : ι → ℝ) {H : ℝ}
    (hH : ∀ f g : ι → ℝ, (∀ i, f i + g i = c i) → (∀ i ∈ w, f i = 0 ∨ g i = 0) →
      energy p s f + energy p t g ≤ H)
    (m : Finset ι) (f g : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (hfg : ∀ i, f i + g i = c i) (hsep : ∀ i ∈ w, i ∉ m → f i = 0 ∨ g i = 0) :
    energy p s f + energy p t g ≤ H := by
  classical
  induction m using Finset.induction_on generalizing f g with
  | empty => exact hH f g hfg fun i hi => hsep i hi (notMem_empty _)
  | @insert j m _ ih =>
    by_cases hj : f j = 0 ∨ g j = 0
    · apply ih f g hf hg hfg
      intro i hi hmi
      by_cases hij : i = j
      · exact hij.symm ▸ hj
      · exact hsep i hi (by simp [hij, hmi])
    have hc : 0 < c j := by
      rw [← hfg j]
      exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne (hf j) (fun e => hj (.inl e.symm))) (hg j)
    let a := f j / c j
    let b := g j / c j
    have ha : 0 ≤ a := div_nonneg (hf j) hc.le
    have hb : 0 ≤ b := div_nonneg (hg j) hc.le
    have hab : a + b = 1 := by
      dsimp only [a, b]
      rw [← add_div, hfg, div_self hc.ne']
    let X := Function.update f j
    let Y := Function.update g j
    have xf (d : ℝ) (hd : 0 ≤ d) (i : ι) : 0 ≤ X d i := by
      by_cases hi : i = j
      · simpa [X, hi] using hd
      · simpa [X, hi] using hf i
    have yg (d : ℝ) (hd : 0 ≤ d) (i : ι) : 0 ≤ Y d i := by
      by_cases hi : i = j
      · simpa [Y, hi] using hd
      · simpa [Y, hi] using hg i
    have endpoints (d e : ℝ) (hd : 0 ≤ d) (he : 0 ≤ e) (heq : d + e = c j)
        (hchoice : d = 0 ∨ e = 0) : energy p s (X d) + energy p t (Y e) ≤ H := by
      apply ih _ _ (xf d hd) (yg e he)
      · intro i
        by_cases hi : i = j
        · simpa [X, Y, hi] using heq
        · simpa [X, Y, hi] using hfg i
      · intro i hi hmi
        by_cases hij : i = j
        · simpa [X, Y, hij] using hchoice
        · simpa [X, Y, hij] using hsep i hi (by simp [hij, hmi])
    have hx := energy_convex hp s ha hb hab (xf (c j) hc.le) (xf 0 le_rfl)
      (f := f) (by
        intro i
        by_cases hi : i = j
        · simp [X, hi, a, div_mul_cancel₀ _ hc.ne']
        · simp [X, hi, ← add_mul, hab])
    have hy := energy_convex hp t ha hb hab (yg 0 le_rfl) (yg (c j) hc.le)
      (f := g) (by
        intro i
        by_cases hi : i = j
        · simp [Y, hi, b, div_mul_cancel₀ _ hc.ne']
        · simp [Y, hi, ← add_mul, hab])
    refine (add_le_add hx hy).trans ?_
    rw [add_add_add_comm, ← mul_add, ← mul_add]
    have h1 := endpoints (c j) 0 hc.le le_rfl (add_zero _) (.inr rfl)
    have h2 := endpoints 0 (c j) le_rfl hc.le (zero_add _) (.inl rfl)
    exact (add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)).trans
      (by rw [← add_mul, hab, one_mul])

/-- Two possibly different partial packings are bounded by the same upper
bound for the one-packing energies on the combined squared coordinates. -/
theorem energy_split_le (hD : ∀ A B, A ⊆ B → D B → D A) (hp : 2 < p)
    {H : ℝ} {c f g : ι → ℝ} (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (hfg : ∀ i, f i + g i = c i) (hH : ∀ u, Admissible D u → energy p u c ≤ H)
    (hs : Admissible D s) (ht : Admissible D t) :
    energy p s f + energy p t g ≤ H := by
  classical
  let w := (s ∪ t).biUnion id
  refine energy_round hp s t (w : Set ι) c ?_ w f g hf hg hfg (fun _ hi hn => False.elim (hn hi))
  intro x y hxy hsep
  obtain ⟨r, hr, hrx, er⟩ := energy_cut hD hp hs (fun i => x i ≠ 0) c x (by
    intro A hA i hi
    have hh := hsep i (mem_biUnion.mpr ⟨A, mem_union.mpr (.inl hA), hi⟩)
    by_cases h : x i = 0
    · simp [h]
    · simp [h, ← hxy, hh.resolve_left h])
  obtain ⟨b, hb, hbx, eb⟩ := energy_cut hD hp ht (fun i => x i = 0) c y (by
    intro A hA i hi
    have hh := hsep i (mem_biUnion.mpr ⟨A, mem_union.mpr (.inr hA), hi⟩)
    by_cases h : x i = 0
    · simp [h, ← hxy]
    · simp [h, hh.resolve_left h])
  obtain ⟨u, hu, eu⟩ := energy_join hp c hr hb (by
    intro A hA B hB
    exact Finset.disjoint_left.mpr fun i hi hj => hrx A hA i hi (hbx B hB i hj))
  rw [← er, ← eb, ← eu]
  exact hH u hu

/-- Clarkson's inequality for arbitrary pairs of packings of finitely
supported vectors. It suffices to bound the mean of their two energies for
each *single* admissible packing. The theorem is valid even when `x` and `y`
have infinite support, since only finitely many coordinates enter a packing. -/
theorem energy_clarkson (hD : ∀ A B, A ⊆ B → D B → D A) (hp : 2 < p)
    (x y : ι → ℝ) {H : ℝ} (hH : ∀ u, Admissible D u →
      (energy p u (fun i => x i ^ 2) + energy p u (fun i => y i ^ 2)) / 2 ≤ H)
    (hs : Admissible D s) (ht : Admissible D t) :
    energy p s (fun i => ((x i + y i) / 2) ^ 2) +
      energy p t (fun i => ((x i - y i) / 2) ^ 2) ≤ H := by
  refine energy_split_le (c := fun i => (x i ^ 2 + y i ^ 2) / 2) hD hp
    (fun i => sq_nonneg _) (fun i => sq_nonneg _) (fun i => by ring) ?_ hs ht
  intro u hu
  have hh : 0 ≤ (1 / 2 : ℝ) := by norm_num
  have he := energy_convex hp u hh hh (by norm_num)
    (fun i => sq_nonneg (x i)) (fun i => sq_nonneg (y i))
    (f := fun i => (x i ^ 2 + y i ^ 2) / 2) (fun i => by ring)
  refine he.trans ?_
  linarith [hH u hu]

end InvariantsUniversality.Omission

#print axioms InvariantsUniversality.Omission.energy_split_le
#print axioms InvariantsUniversality.Omission.energy_clarkson
