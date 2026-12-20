module

public import SKR102OriginalLabeledPieces
public import SKR102OriginalLabeledCutLaw
public import SKR102OriginalLabeledSpinOperator
public import SKR102SpinBathBlockWeyl
public import SKRealSpectralHeat

@[expose] public section


noncomputable section
open Micro Set Finset
open scoped InnerProductSpace BigOperators
namespace SK.PhysicalRenewal.Mehl

variable {n p q : ℕ} {J : Type*}

/-- Literal diagonal insertion on the original, untruncated spin/occupation
space. It neither changes an occupation nor selects an independent spin. -/
def r102OriginalSpinTag (A : Cube n → ℝ) (C : ℝ) (hC : 0≤C)
    (hA : ∀x, |A x|≤C) : R102SpinBath n J →L[ℝ] R102SpinBath n J :=
  realDiagonal (fun i : R102SpinOccupation n J => A i.1) C hC (fun i => hA i.1)

theorem r102_original_spin_tag_at (A : Cube n → ℝ) (C : ℝ) (hC : 0≤C)
    (hA : ∀x, |A x|≤C) (u : R102SpinBath n J) (i : R102SpinOccupation n J) :
    r102OriginalSpinTag A C hC hA u i = A i.1*u i := rfl

theorem r102_original_spin_tag_section (A : Cube n → ℝ) (C : ℝ) (hC : 0≤C)
    (hA : ∀x, |A x|≤C) (x : Cube n) (u : R102BathSector J) :
    r102OriginalSpinTag A C hC hA (r102CubeBathSection x u) =
      A x • r102CubeBathSection x u := by
  classical
  apply lp.ext
  funext i
  rw [r102_original_spin_tag_at]
  change A i.1 * r102CubeBathSection x u i = A x * r102CubeBathSection x u i
  rw [r102_cube_bath_section_at]
  by_cases h : i.1=x
  · rw [if_pos h,h]
  · rw [if_neg h,mul_zero,mul_zero]

/-- Actual root and cut pin, including the seam: every jump of the first
strict calendar has occurred at its right edge, while none has at zero. -/
theorem r102_original_labeled_root_and_cut_pins {β s : ℝ}
    (hs : 0≤s) (hsβ : s≤β) (x : Cube n)
    (l : Fin p→Fin n) (r : Fin q→Fin n) (d : (Fin p→ℝ)×(Fin q→ℝ))
    (hd : d.1∈strictAbsoluteCalendar p s) (he : d.2∈strictAbsoluteCalendar q (β-s)) :
    spinPath (r102TwoSlabJoinedRecord s x l r d) 0=x ∧
    spinPath (r102TwoSlabJoinedRecord s x l r d) s=finish x p (r102LabeledTape p l d.1) := by
  have hvalid := (r102_labeled_valid_calendar l d.1 s).mpr hd
  have H := ((strictAbsoluteCalendar_iff p s d.1).mp hd).1
  constructor
  · change pathAt 0 x (p+q) (r102LabeledTape (p+q) (Fin.append l r)
      (joinedPhysicalCutClock p q s d)) = x
    rw [r102_labeled_joined_path_eq_pieces hs hsβ x l r d hd he,if_pos hs]
    funext j
    rw [r102_labeled_pathAt_bit x l d.1 hvalid]
    have H₀ (i : Fin p) : ¬ d.1 i≤0 := not_le.mpr (H i).1
    simp [r102TimedLabelHits,H₀,spinAfter]
  · change pathAt s x (p+q) (r102LabeledTape (p+q) (Fin.append l r)
      (joinedPhysicalCutClock p q s d)) = finish x p (r102LabeledTape p l d.1)
    rw [r102_labeled_joined_path_eq_pieces hs hsβ x l r d hd he,if_pos le_rfl]
    funext j
    rw [r102_labeled_pathAt_bit x l d.1 hvalid,r102_labeled_finish_bit]
    have H₁ (i : Fin p) : d.1 i≤s := (H i).2.le
    simp [r102TimedLabelHits,r102LabelHits,H₁]

/-- Carry both fixed diagonal tags through a single actual sector-resolved
word. The occurrence of the post-first-slab spin is forced by that word. -/
theorem r102_original_two_tag_sector_factor
    (A B : Cube n→ℝ) {C D : ℝ} (hC : 0≤C) (hD : 0≤D)
    (hA : ∀ x,|A x|≤C) (hB : ∀ x,|B x|≤D)
    (U V : R102SpinBath n J →L[ℝ] R102SpinBath n J)
    (x y : Cube n) (u v : R102BathSector J)
    (hmid : U (r102CubeBathSection x u) = r102CubeBathSection y v) :
    V (r102OriginalSpinTag B D hD hB (U (r102OriginalSpinTag A C hC hA (r102CubeBathSection x u)))) =
      (A x*B y) • V (U (r102CubeBathSection x u)) := by
  calc
    _ = A x • V (r102OriginalSpinTag B D hD hB (U (r102CubeBathSection x u))) := by
      rw [r102_original_spin_tag_section,map_smul,map_smul,map_smul]
    _ = _ := by
      rw [hmid,r102_original_spin_tag_section,map_smul,smul_smul]

/-- Physical coefficient adapter: the output of the first exact labeled
operator word is the sector obtained by its actual finite tape. Its two
multipliers are evaluations of the same path at chronological times 0,s.
Use `SK.Slab18.follow_word` for `hmid`, with its unchanged spatial word. -/
theorem r102_original_two_rooted_tag_coefficient {β s : ℝ}
    (hs : 0≤s) (hsβ : s≤β) (x : Cube n)
    (l : ℕ→Fin n) (r : Fin q→Fin n) (d : (Fin p→ℝ)×(Fin q→ℝ))
    (hd : d.1∈strictAbsoluteCalendar p s) (he : d.2∈strictAbsoluteCalendar q (β-s))
    (A B : Cube n→ℝ) {C D : ℝ} (hC : 0≤C) (hD : 0≤D)
    (hA : ∀ x,|A x|≤C) (hB : ∀ x,|B x|≤D)
    (U V : R102SpinBath n J →L[ℝ] R102SpinBath n J)
    (u v : R102BathSector J)
    (hmid : U (r102CubeBathSection x u) = r102CubeBathSection (r102FollowLabeledFlips x l p) v) :
    let P := r102TwoSlabJoinedRecord s x (fun i : Fin p=>l i.val) r d
    ⟪r102CubeBathSection x u,
      V (r102OriginalSpinTag B D hD hB (U (r102OriginalSpinTag A C hC hA (r102CubeBathSection x u))))⟫_ℝ =
    (A (spinPath P 0)*B (spinPath P s))*⟪r102CubeBathSection x u,V (U (r102CubeBathSection x u))⟫_ℝ := by
  intro P
  obtain ⟨h0,h1⟩ :=
    r102_original_labeled_root_and_cut_pins hs hsβ x (fun i : Fin p=>l i.val) r d hd he
  change spinPath P 0=x at h0
  change spinPath P s=finish x p (r102LabeledTape p (fun i=>l i.val) d.1) at h1
  rw [r102_labeled_finish_eq_fixed_word] at h1
  rw [r102_original_two_tag_sector_factor A B hC hD hA hB U V x _ u v hmid,
    real_inner_smul_right,h0,h1]

/-- The prior per-labeled-word absolute bounds need at most the product of
the two uniform tag caps. This bound is independent of occupation/cell. -/
theorem r102_original_spin_tag_coeff_abs (A B : Cube n→ℝ) {C D : ℝ}
    (hC : 0≤C) (hA : ∀ x,|A x|≤C) (hB : ∀ x,|B x|≤D)
    (x y : Cube n) (z : ℝ) : |(A x*B y)*z|≤(C*D)*|z| := by
  rw [abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (hA x) (hB y) (abs_nonneg _) hC) (abs_nonneg _)

end SK.PhysicalRenewal.Mehl

#print axioms SK.PhysicalRenewal.Mehl.r102_original_spin_tag_section
#print axioms SK.PhysicalRenewal.Mehl.r102_original_labeled_root_and_cut_pins
#print axioms SK.PhysicalRenewal.Mehl.r102_original_two_rooted_tag_coefficient
#print axioms SK.PhysicalRenewal.Mehl.r102_original_spin_tag_coeff_abs
