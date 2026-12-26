import JointGroupsOliveAddressedExact
import Mathlib.Order.CompleteBooleanAlgebra

/-! The last ccc step of §16.3.6, with Boolean truth values for membership
in a named club. All clubs and ladders used for guessing are ground objects. -/

set_option autoImplicit false
open scoped Cardinal
open Order IU.Root.Ch17.JointGroups

universe u v
namespace IU.Model1636
variable {κ ν : Cardinal.{u}} {B : Type v} [CompleteBooleanAlgebra B]

/-- The truth values for the first index at which a family holds are
pairwise disjoint. Their nonzero indices are bounded by regularity and ccc.
Induction then recovers the whole join from that bounded initial segment. -/
theorem ccc_bounded_join (hκ : κ.IsRegular) (huc : ℵ₀ < κ)
    (hccc : ∀ A : Set B, ⊥ ∉ A → A.Pairwise Disjoint → A.Countable)
    (F : IntervalOrdinal κ → B) :
    ∃ b : IntervalOrdinal κ, ∀ t : B, (∀ y ≤ b, F y ≤ t) → (⨆ y, F y) ≤ t := by
  let D := fun y => F y \ (⨆ z, ⨆ _ : z < y, F z)
  have hlt {i j : IntervalOrdinal κ} (h : i < j) : Disjoint (D i) (D j) := by
    have hle : F i ≤ (⨆ z, ⨆ _ : z < j, F z) :=
      le_iSup_of_le i (le_iSup_of_le h le_rfl)
    exact disjoint_sdiff_self_right.mono_left (sdiff_le.trans hle)
  have hd : Pairwise (fun i j => Disjoint (D i) (D j)) := by
    intro i j h
    exact (lt_or_gt_of_ne h).elim hlt (fun hji => (hlt hji).symm)
  let S := {y | D y ≠ ⊥}
  have hi : Set.InjOn D S := by
    intro i hi j _ he
    by_contra hne
    have h := hd hne
    change Disjoint (D i) (D j) at h
    rw [← he] at h
    exact hi (disjoint_self.mp h)
  have hs : S.Countable := by
    apply Set.countable_of_injective_of_countable_image hi
    apply hccc
    · rintro ⟨y, hy, he⟩
      exact hy he
    · rintro _ ⟨i, _, rfl⟩ _ ⟨j, _, rfl⟩ h
      exact hd (fun e => h (congrArg D e))
  obtain ⟨b, hb⟩ := cardinalOrder_bounded_image hκ
    ((Cardinal.le_aleph0_iff_set_countable.mpr hs).trans_lt huc) (fun i : S => i.val)
  refine ⟨b, fun t ht => iSup_le fun y => ?_⟩
  refine wellFounded_lt.induction y (C := fun z => F z ≤ t) ?_
  intro i ih
  by_cases hi : D i = ⊥
  · have hle : F i ≤ (⨆ z, ⨆ _ : z < i, F z) := sdiff_eq_bot_iff.mp hi
    exact hle.trans (iSup_le fun z => iSup_le fun hz => ih z hz)
  · exact ht i (hb ⟨⟨i, hi⟩, rfl⟩)

/-- On the ground club of closure points of the next-point bounds,
every limit ordinal belongs to the named club with truth value top. -/
theorem ccc_club_limits (hκ : κ.IsRegular) (huc : ℵ₀ < κ)
    (hccc : ∀ A : Set B, ⊥ ∉ A → A.Pairwise Disjoint → A.Countable)
    (E : IntervalOrdinal κ → B)
    (hu : ∀ x, (⨆ y, ⨆ _ : x < y, E y) = ⊤)
    (hc : ∀ δ : IntervalOrdinal κ, IsSuccLimit (δ : Ordinal.{u}) →
      (⨅ x, ⨅ _ : x < δ, ⨆ y, ⨆ _ : x < y, ⨆ _ : y < δ, E y) ≤ E δ) :
    ∃ C : Set (IntervalOrdinal κ), IsClub C ∧
      ∀ δ ∈ C, IsSuccLimit (δ : Ordinal.{u}) → E δ = ⊤ := by
  choose b hb using fun x : IntervalOrdinal κ =>
    ccc_bounded_join hκ huc hccc (fun y => ⨆ _ : x < y, E y)
  refine ⟨_, intervalTwoVariableClosure_isClub hκ huc (fun x _ => b x), ?_⟩
  intro δ hδ hlim
  apply eq_top_iff.mpr
  refine le_trans ?_ (hc δ hlim)
  refine le_iInf fun x => le_iInf fun hx => ?_
  rw [← hu x]
  refine hb x _ fun y hy => iSup_le fun hxy => ?_
  exact le_iSup_of_le y (le_iSup_of_le hxy (le_iSup_of_le (hy.trans_lt (hδ x hx x hx)) le_rfl))

/-- The original guesser captures a complete ladder of the named club. -/
theorem ccc_preserves_guessing (hκ : κ.IsRegular) (huc : ℵ₀ < κ)
    (L : IntervalLadderSystem κ ν)
    (hccc : ∀ A : Set B, ⊥ ∉ A → A.Pairwise Disjoint → A.Countable)
    (E : IntervalOrdinal κ → B)
    (hu : ∀ x, (⨆ y, ⨆ _ : x < y, E y) = ⊤)
    (hc : ∀ δ : IntervalOrdinal κ, IsSuccLimit (δ : Ordinal.{u}) →
      (⨅ x, ⨅ _ : x < δ, ⨆ y, ⨆ _ : x < y, ⨆ _ : y < δ, E y) ≤ E δ) :
    ∃ i, ∀ j, E (L.ladder i j) = ⊤ := by
  obtain ⟨C, hC, hlim⟩ := ccc_club_limits hκ huc hccc E hu hc
  obtain ⟨i, hi⟩ := L.guesses C hC
  exact ⟨i, fun j => hlim _ (hi ⟨j, rfl⟩) (L.limit i j)⟩

#print axioms ccc_bounded_join
#print axioms ccc_club_limits
#print axioms ccc_preserves_guessing
end IU.Model1636
