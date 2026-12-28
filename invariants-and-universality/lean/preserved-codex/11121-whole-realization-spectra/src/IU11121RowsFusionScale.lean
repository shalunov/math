import IU11121RowsFrontMass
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
variable {π τ σ : V.obj}
variable {R : V.obj} {side : Bool}

theorem reduce_sustained (mr : V.mem r T)
    (orig : Sustains V κ N p T r α.val β.val) (bp : 0 < β)
    (le : γ*β ≤ δ*α) : Sustains V κ N p T r γ.val δ.val := by
  intro i mi
  obtain ⟨f,b,tr,ge⟩ := (attain_read mr).mp (orig _ mi)
  refine (attain_read mr).mpr ⟨f,b,tr,cancel_pos_right ?_ bp⟩
  calc
    _ = γ*β*number V b := by ring
    _ ≤ δ*α*number V b := mul_le_mul_of_nonneg_right le (ProductSpace.N.nonneg _)
    _ = δ*(α*number V b) := by ring
    _ ≤ δ*(β*number V (V.app f r)) := mul_le_mul_of_nonneg_left ge (ProductSpace.N.nonneg _)
    _ = _ := by ring

theorem high_reduce (mr : V.mem r T)
    (orig : Sustains V κ N p T r α.val (α+1).val) (le : β ≤ α) :
    Sustains V κ N p T r β.val (β+1).val :=
  reduce_sustained mr orig (next_pos α) (by
    rw [mul_add,add_mul,mul_one,one_mul]
    exact add_le_add_right le _)

theorem fusion_allowance {d e a : Iℕ V}
    (dp : 0 < d) (da : 32*d ≤ a) (de : 32*d ≤ e) :
    (a+1)*(e*(d*2+1)+3*(d*2+2)) ≤ e*a*(d*2+2) := by
  have ap : 1 ≤ a := (ge_one dp).trans ((show d ≤ 32*d from
    (le_add_of_nonneg_right (a:=d) (ProductSpace.N.nonneg (31*d))).trans_eq (by ring)).trans da)
  have b₁ : d*2+1 ≤ 3*d := (add_le_add_right (ge_one dp) (d*2)).trans_eq (by ring)
  have b₂ : d*2+2 ≤ 4*d := (add_le_add_right
    (show 2 ≤ d*2 by simpa only [one_mul] using mul_le_mul_of_nonneg_right (ge_one dp) (two_positive V).le) (d*2)).trans_eq (by ring)
  have c : a+1 ≤ a+a := add_le_add_right ap _
  have t : (a+1)*(3*(d*2+2)) ≤ 24*d*a := calc
    _ ≤ (a+a)*(3*(d*2+2)) := mul_le_mul_of_nonneg_right c (ProductSpace.N.nonneg _)
    _ ≤ (a+a)*(3*(4*d)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left b₂ (ProductSpace.N.nonneg _)) (ProductSpace.N.nonneg _)
    _ = _ := by ring
  have total : e*(d*2+1) + (a+1)*(3*(d*2+2)) ≤ e*a := calc
    _ ≤ e*(3*d) + 24*d*a := add_le_add
      (mul_le_mul_of_nonneg_left b₁ (ProductSpace.N.nonneg _)) t
    _ ≤ e*(8*d) + 24*d*a := add_le_add_left
      (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (a:=3*d)
        (ProductSpace.N.nonneg (5*d))).trans_eq (by ring)) (ProductSpace.N.nonneg _)) _
    _ ≤ e*a := by
      apply cancel_pos_left (γ:=4) _ (by
        exact (two_positive V).trans_le ((le_add_of_nonneg_right (a:=2)
          (two_positive V).le).trans_eq (by ring)))
      calc
        _ = e*(32*d) + 3*a*(32*d) := by ring
        _ ≤ e*a + 3*a*e := add_le_add
          (mul_le_mul_of_nonneg_left da (ProductSpace.N.nonneg _))
          (mul_le_mul_of_nonneg_left de (ProductSpace.N.nonneg _))
        _ = _ := by ring
  calc
    _ = a*(e*(d*2+1))+(e*(d*2+1) + (a+1)*(3*(d*2+2))) := by ring
    _ ≤ a*(e*(d*2+1))+e*a := add_le_add_right total _
    _ = _ := by ring

theorem fusion_exp {n k : Iℕ V} (le : n+5 ≤ k) :
    32 * internalExp 2 n ≤ internalExp 2 k := by
  have c : internalExp (2:Iℕ V) 5 = 32 := by
    rw [show (5:Iℕ V) = 0+1+1+1+1+1 by ring,exp_next,exp_next,exp_next,exp_next,exp_next,exp_zero]
    ring
  apply le_trans _ (binary_mono le)
  rw [binary_sum,c,mul_comm]

end
end IU11121.Spectra.FreshRows
