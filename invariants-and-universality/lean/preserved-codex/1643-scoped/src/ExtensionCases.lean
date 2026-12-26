import OmegaRectangle

/-!
The two cases in the proof of Corollary 16.4.3(b) are deductions inside
the respective universes. The existence of a model of GCH and the forcing
construction of the Hechler extension remain external. In the second case
the hypotheses record the power-set estimate and the stages of the reals
with their subsequent dominating reals.
-/

universe u

namespace InvariantsUniversality.FixedMoving
open Cardinal Ordinal Order
open InvariantsUniversality.MissingColors InvariantsUniversality.UnequalAxes
open InvariantsUniversality.Chapter1 InvariantsUniversality.Chapter18
open scoped Cardinal Ordinal

/-- The nice-name bound below ℵ_ω for a ccc iteration of density at most
ℵ₂ over GCH, stated as a condition on the resulting cardinal arithmetic. -/
def SmallPowerBound : Prop :=
  ∀ c : Cardinal.{u}, ℵ₀ ≤ c → c < Komega.{u} → 2 ^ c ≤ max (succ ℵ₁) (succ c)

theorem strong_limit_of_power_bounds (h : SmallPowerBound.{u}) : Komega.{u}.IsStrongLimit := by
  have ho : ℵ₁ < Komega.{u} := aleph_lt_aleph.mpr one_lt_omega0
  have hlim := isSingular_aleph_omega0.{u}.isSuccLimit
  refine ⟨(aleph_pos _).ne', ?_⟩
  intro c hc
  rcases lt_or_ge c ℵ₀ with hsmall | hbig
  · exact (isStrongLimit_aleph0.isStrongPrelimit hsmall).trans_le (aleph0_le_aleph _)
  exact (h c hbig hc).trans_lt (max_lt (hlim.succ_lt ho) (hlim.succ_lt hc))

/-- GCH supplies both the power-set estimate and the upper bound on 𝔟.
The public diagonal argument for countable families supplies the lower bound. -/
theorem gch_case (gch : ∀ c : Cardinal.{u}, ℵ₀ ≤ c → 2 ^ c = succ c) :
    Komega.{u}.IsStrongLimit ∧ Cardinal.lift.{u} printedBoundingNumber = ℵ₁ ∧
    ¬ EndTableUniversal Komega.{u} ℵ₁ ∧ RectangleSize Komega.{u} (2 ^ Komega.{u}) := by
  have hs : Komega.{u}.IsStrongLimit :=
    strong_limit_of_power_bounds fun c hc _ => (gch c hc).trans_le (le_max_right _ _)
  have hu : Cardinal.lift.{u} printedBoundingNumber ≤ ℵ₁ := by
    rw [← printed_omega_bounding_number_agrees]
    exact (boundingNumber_le_two_power le_rfl).trans_eq ((gch _ le_rfl).trans succ_aleph0)
  have hl : ℵ₀ < Cardinal.lift.{u} printedBoundingNumber := by
    simpa only [Cardinal.lift_aleph0] using
      (Cardinal.lift_lt.{0,u}.mpr printedBoundingNumber_aleph0_lt)
  have he : Cardinal.lift.{u} printedBoundingNumber = ℵ₁ :=
    hu.antisymm (succ_aleph0.ge.trans (succ_le_of_lt hl))
  obtain ⟨criterion, _, lower⟩ := omega_rectangle hs
  exact ⟨hs, he, fun h => hu.not_gt (criterion.mp h), lower hu⟩

/-- Every family of at most ℵ₁ functions appears by one stage below ω₂.
That stage's dominating real rules out an unbounded family of that size. -/
theorem large_b_of_stages
    (stage : (ℕ → ℕ) → Label (succ (ℵ₁ : Cardinal.{u})))
    (d : Label (succ (ℵ₁ : Cardinal.{u})) → ℕ → ℕ)
    (dom : ∀ f ξ, stage f ≤ ξ → printedEventuallyDominated f (d ξ)) :
    ℵ₁ < Cardinal.lift.{u} printedBoundingNumber := by
  obtain ⟨F, hF, unbounded⟩ := printedBoundingNumber_hasUnbounded
  apply lt_of_not_ge
  intro hsmall
  have hlt : #(ULift.{u} F) < (succ (ℵ₁ : Cardinal.{u})).ord.cof := by
    rw [mk_uLift, hF, (isRegular_succ aleph0_lt_aleph_one.le).cof_ord]
    exact hsmall.trans_lt (lt_succ _)
  obtain ⟨ξ, hξ⟩ := small_family_bounded_in_ordinal hlt (fun j => stage j.down.val)
  exact unbounded ⟨d ξ, fun f hf => dom f ξ (hξ (ULift.up ⟨f, hf⟩))⟩

/-- The positive case, conditional on the stated outputs of the iteration. -/
theorem hechler_case (power : SmallPowerBound.{u})
    (stage : (ℕ → ℕ) → Label (succ (ℵ₁ : Cardinal.{u})))
    (d : Label (succ (ℵ₁ : Cardinal.{u})) → ℕ → ℕ)
    (dom : ∀ f ξ, stage f ≤ ξ → printedEventuallyDominated f (d ξ)) :
    Komega.{u}.IsStrongLimit ∧ ℵ₁ < Cardinal.lift.{u} printedBoundingNumber ∧
    EndTableUniversal Komega.{u} ℵ₁ ∧ RectangleSize Komega.{u} 1 := by
  have hs := strong_limit_of_power_bounds power
  have hb := large_b_of_stages stage d dom
  obtain ⟨criterion, upper, _⟩ := omega_rectangle hs
  exact ⟨hs, hb, criterion.mpr hb, upper hb⟩

end InvariantsUniversality.FixedMoving

#print axioms InvariantsUniversality.FixedMoving.strong_limit_of_power_bounds
#print axioms InvariantsUniversality.FixedMoving.large_b_of_stages
#print axioms InvariantsUniversality.FixedMoving.gch_case
#print axioms InvariantsUniversality.FixedMoving.hechler_case
