import Subsets

open Set Filter Function Cardinal
open scoped Classical
namespace Pins
universe u x
variable {X : Type x} [MeasurableSpace X] [StandardBorelSpace X] {F : Setoid X}

/-- Count, uniform upper bound, and an extremal virtual class:
every presentation of that class must account for all labels. -/
theorem jump_bounds (mF : MeasurableSet {p : X × X | F.r p.1 p.2})
    (hv : ℵ₀ ≤ vCard.{u,x} F) :
    vCard.{u,x} (jump F) = 2 ^ vCard.{u,x} F ∧
    Supports (vCard.{u,x} F) (jump F) ∧
    ∃ a : Virtual.{u,x} (jump F), ∀ b : Virtual.{u,x} (jump F),
      Eqv (jump F) a.t b.t → vCard.{u,x} F ≤ max ℵ₀ (#b.P) := by
  obtain ⟨c⟩ := has_catalogue.{u,x} mF
  rw [c.v_eq mF] at hv ⊢
  obtain ⟨s,sz,sep,total⟩ := c.small_reps mF hv
  obtain ⟨d,num,small,witness⟩ := jump_catalogue mF s hv sz sep total
  refine ⟨(d.v_eq (meas_jump F mF)).trans num,supports_iff_reps.mpr ?_,witness⟩
  intro a
  obtain ⟨i,hi⟩ := d.total a
  exact ⟨d.rep i,small i,hi⟩

theorem exact_growth (mF : MeasurableSet {p : X × X | F.r p.1 p.2})
    (hv : ℵ₀ ≤ vCard.{u,x} F) :
    vCard.{u,x} (jump F) = 2 ^ vCard.{u,x} F ∧
    uCard.{u,x} (jump F) = vCard.{u,x} F ∧ uCard.{u,x} F ≤ vCard.{u,x} F := by
  obtain ⟨pow,upper,a,sharp⟩ := jump_bounds mF hv
  have least := u_min.{u,x} (meas_jump F mF)
  refine ⟨pow,le_antisymm (least.2 ⟨hv,upper⟩) ?_,u_le_v mF hv⟩
  obtain ⟨b,k,e⟩ := supports_iff_reps.mp least.1.2 a
  exact (sharp b e).trans (max_le least.1.1 k)

/-- Use the lower witness separately at the strict bound. This proves
the successor formula even if v(F) is a singular limit cardinal. -/
theorem exact_pin (mF : MeasurableSet {p : X × X | F.r p.1 p.2})
    (hv : ℵ₀ < vCard.{u,x} F) :
    pinCard.{u,x} (jump F) = Order.succ (vCard.{u,x} F) := by
  obtain ⟨_,upper,a,sharp⟩ := jump_bounds mF hv.le
  refine le_antisymm ((support_iff_pin_le (meas_jump F mF) _).mp upper)
    (Order.succ_le_iff.mpr ?_)
  obtain ⟨b,k,e⟩ := (pin_min.{u,x} (meas_jump F mF)).1 a
  rcases le_max_iff.mp (sharp b e) with le | le
  · exact (hv.not_ge le).elim
  · exact le.trans_lt k

end Pins
#print axioms Pins.jump_bounds
#print axioms Pins.exact_growth
#print axioms Pins.exact_pin
