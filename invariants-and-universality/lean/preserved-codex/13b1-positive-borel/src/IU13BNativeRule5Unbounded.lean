import IU13BWStrong

set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Reflection

namespace IU13B1.RankClock
variable {V : ZFCModel.{0}}

/-- The entire ordinal is a club in the original model. -/
theorem native_full_woodin_club {δ : V.obj} (ina : Inaccessible V δ) :
    clubAt V δ δ := by
  refine ⟨fun _ h => h, ?_, fun _ h _ => h⟩
  intro x xd
  obtain ⟨y, yd, xy, _⟩ := IU13B1.Dom.above_both ina xd xd
  exact ⟨y, yd, xy⟩

/-- Unbounded strength for the exact signed bank. The club theorem
internally marks a single predicate and recovers strength for A itself
while forcing the critical point above the prescribed bound. -/
theorem native_unbounded_bank_strength
    {δ W A α : V.obj} (ina : Inaccessible V δ) (w : levels V δ W)
    (wood : ∀ D, V.sub D (V.app W δ) → ∃ κ, V.mem κ δ ∧ V.Card κ ∧ V.mem V.omega κ ∧
      ∀ l, V.mem κ l → V.mem l δ → Strength V δ D κ l)
    (sub : V.sub A (V.app W δ))
    (αδ : V.mem α δ) (ωα : V.mem V.omega α) :
    ∃ κ, V.mem α κ ∧ V.mem κ δ ∧ V.Card κ ∧ V.mem V.omega κ ∧
      ∀ l, V.mem κ l → V.mem l δ → Strength V δ A κ l := by
  have h : Woodin V δ := ⟨ina, W, w, wood⟩
  obtain ⟨κ, kd, card, _, ak, _, strong⟩ :=
    h.on_club w sub (native_full_woodin_club ina) αδ
  exact ⟨κ, ak, kd, card, (ord_mem ina.1.1 kd).1 _ ak _ ωα, strong⟩

end IU13B1.RankClock
