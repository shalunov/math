module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open Filter
open scoped Topology
namespace Paper3.FrozenShort

def fractionalValue (L θ S D : ℝ) := (L^2-S)/4 - (1-θ)*(L-D)^2/4

-- Direct full-clock moment identity; avoids separate cross-rectangle casework.
theorem exact_fractional_deficit (L θ H Hsq : ℝ) :
    θ*L^2/4 - fractionalValue L θ (4*(L*H-Hsq)) (2*H) =
      θ*L*H - Hsq + (1-θ)*H^2 := by
  unfold fractionalValue
  ring

theorem fractional_majority_bound {L θ w HB HC HBsq HCsq HBC : ℝ}
    (hθ : θ ≤ 1) (hBB : HBsq ≤ w*HB) (hBC : HBC ≤ w*HC) :
    (θ*L-2*w)*HC-HCsq+(θ*L-w)*HB ≤
      θ*L^2/4 - fractionalValue L θ
        (4*(L*(HB+HC)-(HBsq+2*HBC+HCsq))) (2*(HB+HC)) := by
  rw [exact_fractional_deficit]
  have h := mul_nonneg (sub_nonneg.mpr hθ) (sq_nonneg (HB+HC))
  linarith

theorem deleted_set_cost {L θ w HB HC HBsq HCsq HBC m M lam τ p c : ℝ}
    (hθ : θ ≤ 1) (hBB : HBsq ≤ w*HB) (hBC : HBC ≤ w*HC)
    (hweight : 0 ≤ θ*L-2*w) (hb : c*w ≤ (θ*L-w)*HB)
    (hc : (1-4*τ)*p*m ≤ HC) (hcsq : HCsq ≤ p*M + (p*m)^2)
    (hm : 0 ≤ p*m) (hlam : lam ≤ (θ*L-2*w)*(1-4*τ)-p*m) :
    p*(lam*m-M)+c*w ≤
      θ*L^2/4 - fractionalValue L θ
        (4*(L*(HB+HC)-(HBsq+2*HBC+HCsq))) (2*(HB+HC)) := by
  have h₁ := fractional_majority_bound (L:=L) (HCsq:=HCsq) hθ hBB hBC
  have h₂ := mul_le_mul_of_nonneg_left hc hweight
  have h₃ := mul_le_mul_of_nonneg_right hlam hm
  nlinarith

-- This is the last p-scaled absorption in (591–595). Both errors are absorbed
-- before multiplying by p, since no bound pw=O(1) is available.
theorem absorb_deleted_terms (x p G ell L lam C c w : ℝ) (hp : 0 < p)
    (hlam : 0 < lam) (hG : 0 ≤ G) (hell : ell ≤ L) (hw : 0 ≤ w)
    (hsmall : C/p+C*w ≤ c)
    (hx : x ≤ G*ell/(p*lam) + C/p^2 + C*w/p + C*w^2 - c*w) :
    p*x ≤ G*L/lam + C/p := by
  have hh := mul_le_mul_of_nonneg_right hsmall hw
  have he : C*w/p + C*w^2 - c*w ≤ 0 := by
    calc C*w/p + C*w^2 - c*w = (C/p+C*w)*w-c*w := by ring
         _ ≤ 0 := sub_nonpos.mpr hh
  have hL := (div_le_div_iff_of_pos_right (mul_pos hp hlam)).mpr
    (mul_le_mul_of_nonneg_left hell hG)
  have hl : x ≤ G*L/(p*lam)+C/p^2 := by linarith only [hx,he,hL]
  calc p*x ≤ p*(G*L/(p*lam)+C/p^2) := mul_le_mul_of_nonneg_left hl hp.le
       _ = G*L/lam+C/p := by field_simp [hp.ne',hlam.ne'] <;> ring

end Paper3.FrozenShort
#print axioms Paper3.FrozenShort.deleted_set_cost
#print axioms Paper3.FrozenShort.absorb_deleted_terms
