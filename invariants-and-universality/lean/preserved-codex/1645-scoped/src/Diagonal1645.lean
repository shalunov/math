import Arithmetic1645
import UnequalAxesExact

/-! The boundary λ = cf κ. Regularity bounds the initial segment of
any μ-indexed family of functions at each coordinate. The resulting
diagonal function eventually dominates every member. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1645
open Cardinal
open InvariantsUniversality.MissingColors InvariantsUniversality.UnequalAxes
universe u

theorem regular_lt_boundingNumber {μ : Cardinal.{u}} (h : μ.IsRegular) :
    μ < boundingNumber μ := by
  obtain ⟨J, f, hJ, hU⟩ := exists_minimal_unbounded_family h.aleph0_le
  by_contra! hle
  obtain ⟨e⟩ := (Cardinal.le_def J (Label μ)).mp
    ((hJ.trans_le hle).trans_eq (label_card μ).symm)
  let Early (x : Label μ) := {j : J // e j ≤ x}
  have small (x : Label μ) : #(Early x) < μ.ord.cof := by
    rw [h.cof_ord]
    let r : Early x → Set.Iic x := fun j => ⟨e j.val, j.property⟩
    have hr : Function.Injective r := fun _ _ he =>
      Subtype.ext (e.injective (congrArg Subtype.val he))
    exact (mk_le_of_injective hr).trans_lt (mk_Iic_label_lt h.aleph0_le x)
  have bounds (x : Label μ) := small_family_bounded_in_ordinal (small x)
    (fun j : Early x => f j.val x)
  exact hU ⟨fun x => (bounds x).choose,
    fun j => ⟨e j, fun x hx => (bounds x).choose_spec ⟨j, hx⟩⟩⟩

theorem equal_axes_value {κ : Cardinal.{u}} (h : Arithmetic κ) (a : Cardinal.{u}) :
    axisCoverNumber κ a a = if a ≤ ℵ₁ then 1 else Order.succ κ := by
  classical
  have hf : FavorableAxes κ.ord.cof a a ↔ a ≤ ℵ₁ := by
    rw [h.cofinality]
    constructor
    · rintro (hsmall | ⟨he, _⟩)
      · exact hsmall.le
      · exact he.le
    · intro hle
      rcases hle.eq_or_lt with rfl | hlt
      · exact Or.inr ⟨rfl, regular_lt_boundingNumber isRegular_aleph_one⟩
      · exact Or.inl hlt
  simp only [axisCoverNumber, h.power, hf]

theorem groundDecoders {κ a : Cardinal.{u}} (h : Arithmetic κ) (n : ℕ)
    (ha : ℵ₀ ≤ a) (hak : a ≤ κ) :
    ExactDecoderNumber (k := κ) (projections (fun _ : ULift.{u} (Fin (n+2)) => Label a))
      (if a ≤ ℵ₁ then 1 else Order.succ κ) := by
  rw [← equal_axes_value h a]
  exact unequal_axes h.singular h.strong n (fun _ => a) monotone_const (fun _ => ha) hak

end IU1645
end

#print axioms IU1645.regular_lt_boundingNumber
#print axioms IU1645.equal_axes_value
#print axioms IU1645.groundDecoders
