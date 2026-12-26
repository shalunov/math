import RectangleLists
import IUEndUnequalAxesDecoder

universe u

namespace InvariantsUniversality.FixedMoving
open Cardinal Ordinal Order
open InvariantsUniversality.MissingColors InvariantsUniversality.UnequalAxes
open InvariantsUniversality.Chapter1 InvariantsUniversality.Chapter18
open scoped Cardinal Ordinal

/-- The countable axis is lifted solely to fit the universe of indexed projections. -/
abbrev OmegaRows := ULift.{u} ℕ
abbrev OmegaCols := Label (ℵ₁ : Cardinal.{u})
noncomputable abbrev Komega := ℵ_ (ω : Ordinal.{u})

/-- Retain both the indexed universality number and the minimum for ordinary
lists of binary tables. The second conjunct includes attainment. -/
def RectangleSize (k q : Cardinal.{u}) : Prop :=
  ExactDecoderNumber (k := k) (projections (axes OmegaRows.{u} OmegaCols.{u})) q ∧
  ExactList k ℕ OmegaCols.{u} q

/-- The two possible values of the *list* minimum. The single-decoder
criterion is available directly from the public table module. -/
theorem rectangle_size (hs : Komega.{u}.IsStrongLimit) :
    (ℵ₁ < Cardinal.lift.{u} printedBoundingNumber → RectangleSize Komega.{u} 1) ∧
    (Cardinal.lift.{u} printedBoundingNumber ≤ ℵ₁ →
      RectangleSize Komega.{u} (2 ^ Komega.{u})) := by
  have hr : #OmegaRows.{u} = ℵ₀ := by rw [OmegaRows, mk_uLift, mk_nat, lift_aleph0]
  have hc : #OmegaCols.{u} = ℵ₁ := label_card _
  have ht : ℵ₁ ≤ Komega.{u} := aleph_le_aleph.mpr one_lt_omega0.le
  have h := indexed_pair isSingular_aleph_omega0 hs hr.ge
    (hr.trans_le (aleph0_lt_aleph_one.le.trans_eq hc.symm)) (hc.trans_le ht)
  rw [hr, hc] at h
  have favor : FavorableAxes Komega.{u}.ord.cof ℵ₀ ℵ₁ ↔
      ℵ₁ < Cardinal.lift.{u} printedBoundingNumber := by
    have cf : Komega.{u}.ord.cof = ℵ₀ := by simp [Komega]
    rw [cf, FavorableAxes, printed_omega_bounding_number_agrees]
    simp
  constructor
  · intro hlarge
    rw [axisCoverNumber, ite_eq_left (favor.mpr hlarge)] at h
    exact ⟨h, unlift_rows (literal_list h)⟩
  · intro hsmall
    rw [axisCoverNumber, ite_eq_right (mt favor.mp hsmall.not_gt)] at h
    exact ⟨h, unlift_rows (literal_list h)⟩

/-- Corollary 16.4.3(b). The printed bounding number here is the least
size of an unbounded subset of ℕ → ℕ under eventual domination. -/
theorem omega_rectangle (hs : Komega.{u}.IsStrongLimit) :
    (EndTableUniversal Komega.{u} ℵ₁ ↔ ℵ₁ < Cardinal.lift.{u} printedBoundingNumber) ∧
    (ℵ₁ < Cardinal.lift.{u} printedBoundingNumber → RectangleSize Komega.{u} 1) ∧
    (Cardinal.lift.{u} printedBoundingNumber ≤ ℵ₁ →
      RectangleSize Komega.{u} (2 ^ Komega.{u})) := by
  exact ⟨printed_endTable_decoder_iff_small isSingular_aleph_omega0 hs
    (by simp) aleph0_lt_aleph_one.le (aleph_le_aleph.mpr one_lt_omega0.le), rectangle_size hs⟩

end InvariantsUniversality.FixedMoving
