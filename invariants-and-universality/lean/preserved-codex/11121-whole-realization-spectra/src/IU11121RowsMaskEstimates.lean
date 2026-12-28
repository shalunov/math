import IU11121RowsMaskInduction
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


open IU11121.InternalTree
local notation "Iℕ" => IU11121.ProductSpace.N

theorem cancel_pos_right (h : α * γ ≤ β * γ) (p : 0 < γ) : α ≤ β :=
  le_of_not_gt fun e => (times_lt e p).not_ge h

theorem cancel_pos_left (h : γ * α ≤ γ * β) (p : 0 < γ) : α ≤ β := by
  rw [mul_comm γ,mul_comm γ] at h
  exact cancel_pos_right h p

theorem mask_estimates {r s x y a t : Iℕ V}
    (le : a*x + s*t ≤ a*y + r*t) (rs : r ≤ s) (yt : y ≤ t)
    (pa : 0 < a) (pt : 0 < t) : x ≤ y ∧ s ≤ r + a := by
  constructor
  · apply cancel_pos_left _ pa
    apply le_of_add_le_add_right (a:=s*t)
    exact le.trans (add_le_add_right (mul_le_mul_of_nonneg_right rs pt.le) _)
  apply cancel_pos_right _ pt
  rw [add_mul,add_comm]
  exact (le_add_of_nonneg_left (ProductSpace.N.nonneg _)).trans (le.trans
    (add_le_add_left (mul_le_mul_of_nonneg_left yt pa.le) _))

theorem mask_stability {r s x y a t c : Iℕ V}
    (le : a*x + s*t ≤ a*y + r*t) (rs : r ≤ s + c) : a*x ≤ a*y + c*t := by
  apply le_of_add_le_add_right (a:=s*t)
  calc
    _ ≤ a*y + r*t := le
    _ ≤ a*y + (s+c)*t := add_le_add_right (mul_le_mul_of_nonneg_right rs (ProductSpace.N.nonneg _)) _
    _ = _ := by ring

theorem mask_small_error {x y c d a t : Iℕ V}
    (cp : 0 < c) (dp : 0 < d) (eq : a = c*(d*d*d)) (h : t ≤ d*x) :
    a*x + c*t ≤ a*y + d*(c*t) → d*x ≤ d*y+x ∧
    (a*y ≤ a*x + c*t → d*y ≤ d*x+x) := by
  intro le
  have p := times_pos cp (times_pos dp dp)
  subst a
  constructor
  · apply cancel_pos_left _ p
    calc
      _ = c*(d*d*d)*x := by ring
      _ ≤ c*(d*d*d)*x+c*t := le_add_of_nonneg_right (ProductSpace.N.nonneg _)
      _ ≤ c*(d*d*d)*y+d*(c*t) := le
      _ ≤ c*(d*d*d)*y+d*(c*(d*x)) := add_le_add_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h cp.le) dp.le) _
      _ = _ := by ring
  intro up
  apply cancel_pos_left _ p
  calc
    _ = c*(d*d*d)*y := by ring
    _ ≤ c*(d*d*d)*x+c*t := up
    _ ≤ c*(d*d*d)*x+d*(c*t) := add_le_add_right
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (ge_one dp) (ProductSpace.N.nonneg (c*t))) _
    _ ≤ c*(d*d*d)*x+d*(c*(d*x)) := add_le_add_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h cp.le) dp.le) _
    _ = _ := by ring

end
end IU11121.Spectra.FreshRows
