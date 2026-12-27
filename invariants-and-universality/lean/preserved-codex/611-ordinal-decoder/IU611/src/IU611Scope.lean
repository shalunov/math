import IU611CommonReals

/-! Verified parts of §6.1.1. There is no assertion of (1) ⇒ (2) here.
The fully interpreted statement is IU611.QHC. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open IU16410
namespace IU611
universe u
variable {M : Sets.{u}} [z : ZF M]

/-- Existence of the designated objects, attainment at W, the coding
implication (2) ⇒ (3), and the obstruction (3) ⇒ (1). -/
theorem qhc_verified (ad : AD M) :
    ∃ c q w, Cantor M c ∧ Quotient M c q ∧ IsW M w ∧
      SubHC M w ∧ ¬ M.AtMost q w ∧ Simultaneous M w ∧ M.AtMost w w ∧
      ∀ s, SubHC M s → (Simultaneous M s → M.AtMost s w) ∧
        (M.AtMost s w → ¬ M.AtMost q s) := by
  obtain ⟨c,q,w,hc,hq,hw,k,h1,h2,h3,obstruction⟩ := qhc_sharpness ad
  exact ⟨c,q,w,hc,hq,hw,k,h1,h2,h3,fun s hs =>
    ⟨qhc_two_to_three hw hs,obstruction s⟩⟩

/-- The same conclusions under the first-order AD⁺ sentence. -/
theorem qhc_verified_in_language
    (h : IU16410.Formula.holds M.mem (F.params M) F.positiveDeterminacy) :
    ∃ c q w, Cantor M c ∧ Quotient M c q ∧ IsW M w ∧
      SubHC M w ∧ ¬ M.AtMost q w ∧ Simultaneous M w ∧ M.AtMost w w ∧
      ∀ s, SubHC M s → (Simultaneous M s → M.AtMost s w) ∧
        (M.AtMost s w → ¬ M.AtMost q s) :=
  qhc_verified ((F.adPlusH M).mp h).ad

end IU611
