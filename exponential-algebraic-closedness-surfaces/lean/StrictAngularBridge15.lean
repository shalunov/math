module
public import StrictWeylTorus15
public import StrictPolePhase15
@[expose] public section
noncomputable section
open Set Filter Topology UnitAddTorus
namespace EAC.ResultI.Phase15
variable {n d:ℕ}
def angle (t:Fin n→ℝ):Tor n:=fun i=>((t i/(2*Real.pi):ℝ):UnitAddCircle)
def scalarPhase (q:Row n) (x:Fin n→ℝ):ℝ:=∑i,(q i:ℝ)*x i
def toQuot (A:Rows d n) (z:Tor n):Tor d:=fun i=>∑j,(A i j) • z j
theorem torQuot_continuous (A:Rows d n):Continuous (toQuot A):=by unfold toQuot;fun_prop
theorem angle_continuous:Continuous (angle (n:=n)):=by
  apply continuous_pi;intro i
  exact (AddCircle.continuous_mk' (1:ℝ)).comp ((continuous_apply i).div_const _)

theorem toQuot_angle (A:Rows d n) (t:Fin n→ℝ):
    toQuot A (angle t)=angle (fun i=>scalarPhase (A i) t):=by
  funext i
  let k:ℝ→+UnitAddCircle:=QuotientAddGroup.mk' (AddSubgroup.zmultiples (1:ℝ))
  change (∑j,(A i j) • k (t j/(2*Real.pi)))=k ((∑j,(A i j:ℝ)*t j)/(2*Real.pi))
  rw [Finset.sum_div,map_sum]
  apply Finset.sum_congr rfl;intro j _
  rw [←map_zsmul,zsmul_eq_mul,mul_div_assoc]

theorem char_angle (q:Row n) (t:Fin n→ℝ):
    mFourier q (angle t)=Complex.exp ((scalarPhase q t:ℂ)*Complex.I):=by
  change (∏j,fourier (q j) ((t j/(2*Real.pi):ℝ):UnitAddCircle))=_
  simp only [fourier_coe_apply,←Complex.exp_sum]
  apply congrArg Complex.exp
  unfold scalarPhase
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl;intro j _
  have p:(Real.pi:ℂ)≠0:=Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

theorem combine_rows (A:Rows d n) (q:Row d) (t:Fin n→ℝ):
    scalarPhase q (fun i=>scalarPhase (A i) t)=scalarPhase (Matrix.vecMul q A) t:=by
  simp only [scalarPhase,Matrix.vecMul,dotProduct,Int.cast_sum,Int.cast_mul,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _;ring

theorem im_lin (v:Vec n) (q:Row n):(lin q v).im=scalarPhase q (fun i=>(v i).im):=by
  simp [lin,scalarPhase,Complex.mul_im]

theorem quotient_char (A:Rows d n) (q:Row d) (v:Vec n) :
    mFourier q (toQuot A (angle (fun i=>(v i).im)))=Complex.exp (((lin (Matrix.vecMul q A) v).im:ℂ)*Complex.I) := by
  rw [toQuot_angle,char_angle,combine_rows,im_lin]
end EAC.ResultI.Phase15
end
