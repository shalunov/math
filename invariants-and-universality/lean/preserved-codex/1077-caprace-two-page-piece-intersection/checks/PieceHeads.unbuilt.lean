import IU1077LocalBankReadback
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open IU1077.Cap.Development.Incidence
open IU1077.Cap.Development.Incidence.Sewing
#print Pattern.Stroke
#print Pattern.SignedFace
#print Pattern.faceLabel
#check @Pattern.raw_contour
#check @Raw.opposite_exists
#check @Pattern.bank_some
#check @Pattern.bank_noncrossing
#check @Pattern.BankStep.ordered
#check @Pattern.local_bank_ranks
#check @Pattern.local_bounds
#check @Pattern.local_before
#check @Pattern.local_before_border
#check @Pattern.front_val
#check @Pattern.rear_val
#check @Pattern.rim_val
#check @Pattern.border_val
#check @Pattern.site_free
#check @Pattern.signedEquiv
#check @Pattern.local_bank_readback
#check @Pattern.signed_triangle
#check @Pattern.signed_exterior
#check @Pattern.occ_at
#check @Pattern.onExterior_step
#check @Nat.cast_lt
#check @Nat.cast_le
#check @mul_lt_mul
#check @mul_lt_mul_of_pos_left
#check @mul_nonneg
#check @mul_eq_zero
#check @mul_left_cancel₀
#synth LinearOrder ℝ
#synth Field ℝ
#synth IsStrictOrderedRing ℝ
