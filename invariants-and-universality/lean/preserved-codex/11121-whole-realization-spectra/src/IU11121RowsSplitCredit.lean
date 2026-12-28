import IU11121RowsTicketEquivalence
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
variable {κ : Measured.Kind} {N Φ P : V.obj}

def splitFactor (k : Iℕ V) : Iℕ V := internalExp 2 (internalExp 2 k)

theorem mask_margin (k : Iℕ V) :
    splitFactor k + 2 * splitFactor k * splitFactor k ≤ maskFactor k := by
  let x := internalExp (V:=V) 2 k
  let l := splitFactor k
  have le : 1 ≤ x := ge_one (exp_pos (two_positive V) k)
  have lp : 0 < l := exp_pos (two_positive V) x
  have ge : 2 ≤ l := by
    have t := binary_mono le
    rw [show (1 : Iℕ V) = 0 + 1 from (zero_add _).symm,exp_next,exp_zero,one_mul] at t
    exact t
  have lb : 1 ≤ l := ge_one lp
  have eq : maskLimit k = x+x+(x+x)+(x+x+(x+x)) := by
    unfold maskLimit
    simp only [smallNum,← add_assoc,add_zero,exp_next]
    unfold x
    ring
  have d : l*l*(l*l) ≤ maskFactor k := by
    unfold maskFactor
    rw [eq]
    have b := binary_mono (le_add_of_nonneg_right (a:=x+x+(x+x))
      (ProductSpace.N.nonneg (x+x+(x+x))))
    rw [binary_sum (x+x) (x+x),binary_sum x x] at b
    exact b
  have ll : l ≤ l*l := by simpa only [mul_one] using mul_le_mul_of_nonneg_left lb lp.le
  change l+2*l*l ≤ _
  calc
    _ ≤ l*l + 2*l*l := add_le_add_left ll _
    _ ≤ (2:Iℕ V)*l*l + 2*l*l := add_le_add_left
      (by rw [mul_assoc];simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (ge_one (two_positive V)) (ProductSpace.N.nonneg (l*l))) _
    _ = (2*2)*(l*l) := by ring
    _ ≤ l*l*(l*l) := mul_le_mul_of_nonneg_right
      (mul_le_mul ge ge (two_positive V).le lp.le) (ProductSpace.N.nonneg _)
    _ ≤ _ := d

theorem combine_credit {l d a b c u t x r : Iℕ V}
    (margin : l + 2*l*l ≤ d) (de : d = 1 + r) (enough : t ≤ l*x)
    (sum : x ≤ a + b) (left : r*a ≤ c + t) (right : r*b ≤ u + t) :
    l * (d*x) ≤ l * (c+u) + d*x := by
  calc
    _ = l * (r*x) + l*x := by rw [de];ring
    _ ≤ l * (r*(a+b)) + l*x := add_le_add_left
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left sum (ProductSpace.N.nonneg _))
        (ProductSpace.N.nonneg _)) _
    _ ≤ l * (c+t+(u+t)) + l*x := by
      rw [mul_add r]
      exact add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add left right)
        (ProductSpace.N.nonneg _)) _
    _ ≤ l * (c+l*x+(u+l*x)) + l*x := add_le_add_left
      (mul_le_mul_of_nonneg_left (add_le_add (add_le_add_right enough _) (add_le_add_right enough _))
        (ProductSpace.N.nonneg _)) _
    _ = l*(c+u) + (l+2*l*l)*x := by ring
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right margin (ProductSpace.N.nonneg _)) _

end
end IU11121.Spectra.FreshRows
