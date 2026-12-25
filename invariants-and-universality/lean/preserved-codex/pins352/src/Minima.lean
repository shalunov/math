import Counting
import Reflect

open Set Filter Function Cardinal
open scoped Classical

namespace Pins
universe u x
variable {X : Type x} [MeasurableSpace X] [StandardBorelSpace X] {F : Setoid X}

/-- Even before imposing infinitude we have a uniform bound. -/
theorem cardinal_bound (mF : MeasurableSet {p : X × X | F.r p.1 p.2}) :
    Supports (max ℵ₀ (vCard.{u,x} F)) F := by
  obtain ⟨c⟩ := has_catalogue.{u,x} mF
  rw [c.v_eq mF]
  exact support_reflect mF c.rep c.total (le_max_left _ _) (le_max_right _ _)

theorem u_min (mF : MeasurableSet {p : X × X | F.r p.1 p.2}) :
    IsLeast {μ : Cardinal.{u} | ℵ₀ ≤ μ ∧ Supports μ F} (uCard.{u,x} F) :=
  ⟨csInf_mem ⟨_,le_max_left _ _,cardinal_bound mF⟩,fun _ h => csInf_le' h⟩

theorem pin_min (mF : MeasurableSet {p : X × X | F.r p.1 p.2}) :
    IsLeast {κ : Cardinal.{u} | StrictBound κ F} (pinCard.{u,x} F) :=
  ⟨csInf_mem ⟨_,strict_succ_iff.mpr (cardinal_bound mF)⟩,fun _ h => csInf_le' h⟩

theorem support_iff_pin_le (mF : MeasurableSet {p : X × X | F.r p.1 p.2})
    (μ : Cardinal.{u}) :
    Supports μ F ↔ pinCard.{u,x} F ≤ Order.succ μ := by
  constructor
  · exact fun h => (pin_min mF).2 (strict_succ_iff.mpr h)
  · intro le
    apply strict_succ_iff.mp
    intro a
    obtain ⟨b,lt,e⟩ := (pin_min mF).1 a
    exact ⟨b,lt.trans_le le,e⟩

/-- The printed definition of u with the strict pinned cardinal. -/
theorem u_printed (mF : MeasurableSet {p : X × X | F.r p.1 p.2}) :
    IsLeast {μ : Cardinal.{u} | ℵ₀ ≤ μ ∧ pinCard.{u,x} F ≤ Order.succ μ} (uCard.{u,x} F) := by
  simp only [← support_iff_pin_le mF]
  exact u_min mF

theorem u_le_v (mF : MeasurableSet {p : X × X | F.r p.1 p.2})
    (hv : ℵ₀ ≤ vCard.{u,x} F) : uCard.{u,x} F ≤ vCard.{u,x} F := by
  have h := cardinal_bound.{u,x} mF
  rw [max_eq_right hv] at h
  exact (u_min mF).2 ⟨hv,h⟩

theorem Catalogue.small_reps (c : Catalogue.{u,x} F)
    (mF : MeasurableSet {p : X × X | F.r p.1 p.2}) (h : ℵ₀ ≤ #c.I) :
    ∃ s : c.I → Virtual.{u,x} F, (∀ i, #(s i).P ≤ #c.I) ∧
      (∀ i j, Eqv F (s i).t (s j).t → i = j) ∧
      (∀ a : Virtual.{u,x} F, ∃ i, Eqv F a.t (s i).t) := by
  have bound := support_reflect mF c.rep c.total h le_rfl
  choose s sz eq using fun i => supports_iff_reps.mp bound (c.rep i)
  refine ⟨s,sz,fun i j e => c.sep _ _ ?_,?_⟩
  · exact virtual_trans mF (eq i) (virtual_trans mF e (eq j).flip)
  · intro a
    obtain ⟨i,ha⟩ := c.total a
    exact ⟨i,virtual_trans mF ha (eq i)⟩
end Pins
#print axioms Pins.cardinal_bound
#print axioms Pins.pin_min
#print axioms Pins.u_printed
#print axioms Pins.u_le_v
#print axioms Pins.Catalogue.small_reps
