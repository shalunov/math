import CountableSquare
import SingularAlgebra
import SingularSquare
import ShiftAndBound

universe u

namespace InvariantsUniversality.FixedMoving
open Cardinal Ordinal Order InvariantsUniversality.MissingColors
open scoped Cardinal Ordinal

/-- The two universality notions separate at the singular strong limit ℶω. -/
theorem beth_omega_witness :
    let k := ℶ_ (ω : Ordinal.{u})
    k.IsSingular ∧ k.IsStrongLimit ∧ ModelUniversal (Label k) ∧ ¬ Sierpinski (Label k) := by
  let k := ℶ_ (ω : Ordinal.{u})
  have hs : k.IsStrongLimit := isStrongLimit_beth.mpr isSuccLimit_omega0.isSuccPrelimit
  have hc : k.ord.cof = ℵ₀ :=
    (cof_map_of_isNormal (isNormal_ord.comp isNormal_beth) isSuccLimit_omega0).trans cof_omega0
  have hk : k.IsSingular := ⟨aleph0_le_beth _, fun h =>
    (beth_strictMono omega0_pos).ne (beth_zero.trans (hc.symm.trans h))⟩
  exact ⟨hk, hs, singular_model hk hs, (singular_square hk).2.2⟩

/-- The chapter allows every infinite cardinal. The countable square
already separates the two notions in the other direction. -/
theorem countable_witness :
    CommonSierpinski (Label (ℵ₀ : Cardinal.{u})) ∧ ¬ ModelUniversal (Label (ℵ₀ : Cardinal.{u})) :=
  ⟨(common_iff_separate le_rfl).mpr countable_sierpinski,
    fun h => aleph0_lt_continuum.not_ge (continuum_le_model le_rfl h)⟩

/-- Conditional, uncountable version in the proof. The premises are the
two outputs of LMSW Theorem 5.13 inside its extension. -/
theorem lmsw_uncountable (gap : (ℵ₁ : Cardinal.{u}) < 𝔠)
    (univ : Sierpinski (Label (ℵ₁ : Cardinal.{u}))) :
    (CommonSierpinski (Label (ℵ₁ : Cardinal.{u})) ∧ ¬ ModelUniversal (Label (ℵ₁ : Cardinal.{u}))) ∧
    ¬ (∀ k : Cardinal.{u}, ℵ₀ < k → Sierpinski (Label k) → ModelUniversal (Label k)) := by
  have no : ¬ ModelUniversal (Label (ℵ₁ : Cardinal.{u})) :=
    fun h => gap.not_ge (continuum_le_model aleph0_lt_aleph_one.le h)
  exact ⟨⟨(common_iff_separate aleph0_lt_aleph_one.le).mpr univ, no⟩,
    fun h => no (h _ aleph0_lt_aleph_one univ)⟩

/-- Corollary 16.4.3(c), as failures of the two universal implications
for infinite cardinals, with the positive exponentiation hypothesis. -/
theorem comparisons :
    (¬ ∀ k : Cardinal.{u}, ℵ₀ ≤ k → ModelUniversal (Label k) → CommonSierpinski (Label k)) ∧
    (¬ ∀ k : Cardinal.{u}, ℵ₀ ≤ k → CommonSierpinski (Label k) → ModelUniversal (Label k)) ∧
    (∀ k : Cardinal.{u}, ℵ₀ ≤ k → k ^ ℵ₀ = k → Sierpinski (Label k) → ModelUniversal (Label k)) := by
  obtain ⟨hk, _, yes, no⟩ := beth_omega_witness.{u}
  exact ⟨fun h => no (separate_of_common (h _ hk.aleph0_le yes)),
    fun h => countable_witness.2 (h _ le_rfl countable_witness.1), fun _ => model_of_sierpinski⟩

end InvariantsUniversality.FixedMoving
