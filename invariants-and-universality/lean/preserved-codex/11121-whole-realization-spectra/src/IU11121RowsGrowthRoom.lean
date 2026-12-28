import IU11121RowsBinarySums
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

def maskLimit (k : Iℕ V) : Iℕ V := internalExp 2 (k+smallNum V 3)
def maskFactor (k : Iℕ V) : Iℕ V := internalExp 2 (maskLimit k)
def maskAllowance (k : Iℕ V) : Iℕ V :=
  maskLimit k * (maskFactor k * maskFactor k * maskFactor k)

theorem limit_gt (k : Iℕ V) : (1+1: Iℕ V) < maskLimit k := by
  have a : (1+1 : Iℕ V) ≤ smallNum V 3 := by
    simp only [smallNum,zero_add]
    exact le_add_of_nonneg_right (ProductSpace.N.nonneg _)
  exact lt_of_le_of_lt (a.trans (le_add_of_nonneg_left (ProductSpace.N.nonneg k)))
    (binary_dominates _)

theorem mask_growth (k : Iℕ V) : maskLimit k + maskAllowance k ≤
    internalExp 2 (internalExp 2 (k+k+smallNum V 7)) := by
  let c := maskLimit k
  let d := maskFactor k
  have cp : 0 < c := exp_pos (two_positive V) (k+smallNum V 3)
  have dp : 0 < d := exp_pos (two_positive V) c
  have cd : c ≤ d := (binary_dominates c).le
  have dd : (1+1 : Iℕ V) ≤ d := (limit_gt k).le.trans cd
  have eq : internalExp 2 (k+k+smallNum V 7) = c*c*2 := by
    have e : k+k+smallNum V 7 = (k+smallNum V 3)+(k+smallNum V 3)+1 := by
      simp only [smallNum]
      ring
    rw [e,exp_next,binary_sum]
    rfl
  have ge : c+c+c+c+c ≤ c*c*2 := by
    have le : (1+1+1 : Iℕ V) ≤ c := step_le.mpr (limit_gt k)
    calc
      _ ≤ c+c+c+c+c+c := le_add_of_nonneg_right (ProductSpace.N.nonneg _)
      _ = c*(1+1+1)*2 := by ring
      _ ≤ c*c*2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left le cp.le) (two_positive V).le
  have big := binary_mono ge
  rw [binary_sum,binary_sum,binary_sum,binary_sum] at big
  rw [eq]
  apply le_trans _ big
  change c + c*(d*d*d) ≤ d*d*d*d*d
  have n := ProductSpace.N.nonneg (d*d*d)
  calc
    _ ≤ c*(d*d*d) + c*(d*d*d) := add_le_add_left
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (ge_one (times_pos (times_pos dp dp) dp)) cp.le) _
    _ = (1+1)*c*(d*d*d) := by ring
    _ ≤ d*d*(d*d*d) := mul_le_mul_of_nonneg_right (mul_le_mul dd cd cp.le dp.le) n
    _ = d*d*d*d*d := by ring

theorem growth_room (h : Growth V.toSets α.val β.val γ.val) :
    β + (maskLimit α + maskAllowance α) ≤ γ := by
  unfold Growth at h
  rw [← num_val V 7,← num_val V 3] at h
  obtain ⟨a,b,c,w,r,s,t,u,z,x,y,v,ha,hb,hc,hw,hr,hs,ht,hu,hz,hx,hy,hv,lt⟩ := h
  rw [add_iff] at ha hr
  subst a r
  rw [add_iff] at hb
  subst b
  rw [binary_power] at hc hs
  subst c s
  rw [binary_power] at hw ht
  subst w t
  rw [← next_val,mul_iff] at hu
  subst u
  let δ : Iℕ V := ⟨z,hx.2.1⟩
  have eq := ProductSpace.N.ext ((add_iff (B:=δ)).mp hz)
  rw [← next_val] at hy
  have xeq := (power_read (β:=δ)).mp hx
  have yeq := (power_read (β:=δ)).mp hy
  rw [yeq] at lt
  rw [xeq,mul_iff] at hv
  subst v
  rw [eq]
  refine add_le_add ?_ ((mask_growth α).trans (increment_lower (ProductSpace.N.lt.mpr lt)))
  rw [add_mul,one_mul]
  exact le_add_of_nonneg_left (ProductSpace.N.nonneg _)

end
end IU11121.Spectra.FreshRows
