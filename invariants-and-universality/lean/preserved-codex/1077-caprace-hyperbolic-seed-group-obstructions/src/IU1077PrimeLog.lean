import IU1077GradedAlternatives
import Mathlib.GroupTheory.PGroup
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Graded.Parameters
noncomputable section
open Presentation Graded Function Subgroup
variable (P : Parameters)

abbrev Fr := ZMod P.p.val
local instance : Fact (P.p.val.Prime) := ⟨P.p.property⟩

/-- Signed relator coordinates of the central pth power of an actual
lift, reduced modulo p. A choice of coordinates exists without
independence. We track independence explicitly in the uniqueness lemmas. -/
def centralPow (u : P.Ext) : Relations P.relator :=
  ⟨u ^ P.p.val,MonoidHom.mem_ker.mpr ((map_pow P.out u _).trans (P.exponent _))⟩

def intLog (u : P.Ext) : Tags P.Label :=
  (read_onto P.relator (P.centralPow u)).choose

def modLog (u : P.Ext) (i : P.Label) : P.Fr := ((P.intLog u).toAdd i : ℤ)

theorem log_spec (u : P.Ext) : read P.relator (P.intLog u) = P.centralPow u :=
  (read_onto P.relator (P.centralPow u)).choose_spec

theorem cen (u : P.Ext) (v : P.Ext) : Commute v (u ^ P.p.val) :=
  mem_center_iff.mp (central P.limitMap (P.centralPow u).property) v

variable (hr : Injective (read P.relator))
include hr

theorem log_mul {u v : P.Ext} (h : Commute u v) (i : P.Label) :
    P.modLog (u*v) i = P.modLog u i + P.modLog v i := by
  have e : P.intLog (u*v) = P.intLog u * P.intLog v := by
    apply hr
    rw [map_mul,log_spec,log_spec,log_spec]
    exact Subtype.ext (h.mul_pow _)
  simp [modLog,e]

theorem log_one (i : P.Label) : P.modLog 1 i = 0 := by
  have t := P.log_mul hr (Commute.refl 1) i
  rw [one_mul] at t
  exact (add_left_cancel ((add_zero _).trans t)).symm

theorem log_inv (u : P.Ext) (i : P.Label) : P.modLog u⁻¹ i = - P.modLog u i := by
  have e := P.log_mul hr (Commute.refl u).inv_left i
  rw [inv_mul_cancel,P.log_one hr] at e
  exact eq_neg_of_add_eq_zero_left e.symm

theorem log_pow (u : P.Ext) (n : ℕ) (i : P.Label) :
    P.modLog (u^n) i = n * P.modLog u i := by
  induction n with
  | zero => rw [pow_zero,P.log_one hr,Nat.cast_zero,zero_mul]
  | succ n ih =>
    rw [pow_succ,P.log_mul hr ((Commute.refl u).pow_left n),ih,Nat.cast_succ,add_mul,one_mul]

theorem log_zpow (u : P.Ext) (n : ℤ) (i : P.Label) :
    P.modLog (u^n) i = n * P.modLog u i := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast,zpow_natCast,P.log_pow hr,Int.cast_natCast]
  | negSucc n =>
    rw [zpow_negSucc,P.log_inv hr,P.log_pow hr,Int.cast_negSucc,neg_mul,Nat.cast_succ]

theorem log_conj (u v : P.Ext) (i : P.Label) :
    P.modLog (v*u*v⁻¹) i = P.modLog u i := by
  have e : P.intLog (v*u*v⁻¹) = P.intLog u := by
    apply hr
    rw [log_spec,log_spec]
    apply Subtype.ext
    change (v*u*v⁻¹)^P.p.val = u^P.p.val
    rw [conj_pow,(P.cen u v).eq,mul_inv_cancel_right]
  rw [modLog,e]; rfl

theorem log_over {u v : P.Ext} (h : P.out u = P.out v) (i : P.Label) :
    P.modLog u i = P.modLog v i := by
  obtain ⟨w,hw⟩ := P.discrepancy u v h
  have he : P.intLog u = w ^ P.p.val * P.intLog v := by
    apply hr
    rw [log_spec,map_mul,map_pow,log_spec]
    exact Subtype.ext hw
  simp only [modLog,he,toAdd_mul,toAdd_pow,Finsupp.add_apply,Finsupp.smul_apply,
    nsmul_eq_mul,Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,zero_mul,zero_add]

end
end IU1077.Graded.Parameters
