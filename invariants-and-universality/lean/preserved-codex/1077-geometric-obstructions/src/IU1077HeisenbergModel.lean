import IU1077VertexKernel
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.SpecificGroups.Dihedral
set_option autoImplicit false
open scoped Classical commutatorElement
namespace IU1077.Cap.Development
open Function Subgroup Letter
abbrev F := ZMod 7
abbrev D := DihedralGroup 73

/-- Symplectic coordinates. The third coordinate of the old normal
form z^i y^j x^k is 2i − jk. -/
@[ext] structure H where
  u : F
  v : F
  c : F
deriving DecidableEq

instance H1 : One H := ⟨ ⟨0,0,0⟩⟩
instance HM : Mul H := ⟨fun p q => ⟨p.u+q.u,p.v+q.v,p.c+q.c+(p.u*q.v-p.v*q.u)⟩⟩
instance HI : Inv H := ⟨fun p => ⟨-p.u,-p.v,-p.c⟩⟩

theorem mul_coords (p q : H) :
    p*q = ⟨p.u+q.u,p.v+q.v,p.c+q.c+(p.u*q.v-p.v*q.u)⟩ := rfl
theorem inv_coords (p : H) : p⁻¹ = ⟨-p.u,-p.v,-p.c⟩ := rfl
theorem one_coords : (1 : H) = ⟨0,0,0⟩ := rfl

instance : Group H where
  one_mul p := by simp only [mul_coords,one_coords]; ext <;> ring
  mul_one p := by simp only [mul_coords,one_coords]; ext <;> ring
  mul_assoc p q s := by simp only [mul_coords]; ext <;> ring
  inv_mul_cancel p := by simp only [mul_coords,inv_coords,one_coords]; ext <;> ring

def coordinates : H ≃ F × F × F where
  toFun p := (p.u,p.v,p.c)
  invFun p := ⟨p.1,p.2.1,p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype H := Fintype.ofEquiv _ coordinates.symm

theorem size_H : Nat.card H = 343 := by
  rw [Nat.card_congr coordinates,Nat.card_eq_fintype_card]
  simp [F,Fintype.card_prod,ZMod.card]

theorem powers (p : H) (n : ℕ) :
    p^n = ⟨n*p.u,n*p.v,n*p.c⟩ := by
  induction n with
  | zero => simp [one_coords]
  | succ n ih =>
    rw [pow_succ,ih,mul_coords]
    ext <;> dsimp <;> push_cast <;> ring

theorem period_seven (p : H) : p^7 = 1 := by
  rw [powers,one_coords]
  simp only [show ((7:ℕ) : F) = 0 from ZMod.natCast_self 7,zero_mul]

def Xh : H := ⟨1,0,0⟩
def Yh : H := ⟨0,1,0⟩
def Zh : H := ⟨0,0,2⟩
def trD : D := .sr 0
def rot : D := .r 1

def onH : Letter → H
  | X => Xh
  | Y => Yh
  | Z => Zh
  | _ => 1

def onD : Letter → D
  | T => trD
  | R => rot
  | _ => 1

theorem hrels : ⁅Xh,Yh⁆ = Zh ∧ ⁅Xh,Zh⁆ = 1 ∧ ⁅Yh,Zh⁆ = 1 := by
  simp only [commutatorElement_def,mul_coords,inv_coords,one_coords,Xh,Yh,Zh]
  decide +kernel

theorem drels : trD^2 = 1 ∧ rot^73 = 1 ∧ trD*rot*trD*rot = 1 := by
  open DihedralGroup in
  simp only [trD,rot,pow_two,sr_mul_self,r_one_pow_n,sr_mul_r,sr_mul_sr,r_mul_r,
    zero_add,zero_sub,neg_add_cancel,r_zero,true_and]

noncomputable def η : E →* H :=
  PresentedGroup.toGroup (f := onH) (by
    apply (eval_words _).mpr
    obtain ⟨a,b,c⟩ := hrels
    simp [words,onH,period_seven,a,b,c])

noncomputable def δ : E →* D :=
  PresentedGroup.toGroup (f := onD) (by
    apply (eval_words _).mpr
    obtain ⟨a,b,c⟩ := drels
    simp [words,onD,a,b,c])

@[simp] theorem η_gen (i : Letter) : η (gen i) = onH i := PresentedGroup.toGroup.of _
@[simp] theorem δ_gen (i : Letter) : δ (gen i) = onD i := PresentedGroup.toGroup.of _

theorem b_coords (i j k : ℕ) : η (b (i,j,k)) = ⟨k,j,2*i-j*k⟩ := by
  simp only [b,x,y,z,map_mul,map_pow,η_gen,onH,powers,mul_coords,Xh,Yh,Zh]
  ext <;> dsimp <;> ring

theorem a_coords (i : ℕ) : δ (a i) = .sr i := by
  simp [a,t,r,onD,trD,rot,DihedralGroup.sr_mul_r]

end IU1077.Cap.Development
