import EvaluationAxes16410
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU16410.Vec
open ZFCModel Modulus
universe u
variable {M : ZFCModel.{u}} {P : Modulus M} {θ : M.obj}

structure Triple (E : Axes P θ) where
  x : Vec P θ
  y : Dual P θ
  z : P.R
  hx : E.L.has x
  hy : E.R.has y

def encode (x : Vec P θ) (y : Dual P θ) (z : P.R) :=
  M.ordered x.code (M.ordered y.code z.n.val)

theorem encode_inj {x u : Vec P θ} {y v : Dual P θ} {z w : P.R}
    (h : encode x y z = encode u v w) : x=u ∧ y=v ∧ z=w := by
  obtain ⟨a,b⟩ := ordered_inj (M := M) h
  obtain ⟨c,d⟩ := ordered_inj (M := M) b
  exact ⟨Vec.eq a,Vec.eq c,R.eq d⟩

theorem lin_zero {y : Dual P θ} (h : linear y) : y.atI (0 : Vec P θ).code = 0 := by
  have q := h 0 0
  rw [zero_add] at q
  exact add_left_cancel (q.symm.trans (add_zero _).symm)

theorem lin_neg {y : Dual P θ} (h : linear y) (x : Vec P θ) :
    y.atI (-x).code = -y.atI x.code := by
  apply eq_neg_of_add_eq_zero_left
  rw [←h,neg_add_cancel,lin_zero h]

namespace Triple
variable {E : Axes P θ}
def code (a : Triple E) := encode a.x a.y a.z
theorem ext {a b : Triple E} (l : a.x=b.x) (r : a.y=b.y) (z : a.z=b.z) : a=b := by
  cases a; cases b; cases l; cases r; cases z; rfl
theorem inj {a b : Triple E} (e : a.code=b.code) : a=b := by
  obtain ⟨l,r,z⟩ := encode_inj e; exact ext l r z

instance : One (Triple E) := ⟨⟨0,0,0,E.L.zero,E.R.zero⟩⟩
instance : Mul (Triple E) :=
  ⟨fun a b => ⟨a.x+b.x,a.y+b.y,a.z+b.z+b.y.atI a.x.code,E.L.add a.hx b.hx,E.R.add a.hy b.hy⟩⟩
instance : Inv (Triple E) :=
  ⟨fun a => ⟨-a.x,-a.y,-a.z+a.y.atI a.x.code,E.L.neg a.hx,E.R.neg a.hy⟩⟩

@[simp] theorem one_x : (1 : Triple E).x=0 := rfl
@[simp] theorem one_y : (1 : Triple E).y=0 := rfl
@[simp] theorem one_z : (1 : Triple E).z=0 := rfl
@[simp] theorem mul_x (a b : Triple E) : (a*b).x=a.x+b.x := rfl
@[simp] theorem mul_y (a b : Triple E) : (a*b).y=a.y+b.y := rfl
@[simp] theorem mul_z (a b : Triple E) : (a*b).z=a.z+b.z+b.y.atI a.x.code := rfl
@[simp] theorem inv_x (a : Triple E) : (a⁻¹).x= -a.x := rfl
@[simp] theorem inv_y (a : Triple E) : (a⁻¹).y= -a.y := rfl
@[simp] theorem inv_z (a : Triple E) : (a⁻¹).z= -a.z+a.y.atI a.x.code := rfl

instance : Group (Triple E) where
  one_mul a := by
    apply ext <;> simp only [mul_x,mul_y,mul_z,one_x,one_y,one_z,zero_add,lin_zero (E.lin _ a.hy),add_zero]
  mul_one a := by
    apply ext <;> simp only [mul_x,mul_y,mul_z,one_x,one_y,one_z,zero_at a.x.valid,add_zero]
  inv_mul_cancel a := by
    apply ext
    · rw [mul_x,inv_x,neg_add_cancel,one_x]
    · rw [mul_y,inv_y,neg_add_cancel,one_y]
    · rw [mul_z,inv_x,inv_z,lin_neg (E.lin _ a.hy),add_right_comm (-a.z) _ a.z,neg_add_cancel,zero_add,
        add_neg_cancel,one_z]
  mul_assoc a b c := by
    apply ext
    · simp only [mul_x,add_assoc]
    · simp only [mul_y,add_assoc]
    · simp only [mul_z,mul_x,mul_y,E.lin _ c.hy a.x b.x,add_at _ _ a.x.valid]
      ac_rfl

def center (E : Axes P θ) (r : P.R) : Triple E := ⟨0,0,r,E.L.zero,E.R.zero⟩
theorem central (a : Triple E) (r : P.R) : center E r * a = a * center E r := by
  apply ext
  · exact add_comm _ _
  · exact add_comm _ _
  · change r+a.z+a.y.atI (0 : Vec P θ).code=a.z+r+(0 : Dual P θ).atI a.x.code
    rw [lin_zero (E.lin _ a.hy),zero_at a.x.valid,add_comm r]

theorem center_ne (E : Axes P θ) : center E 1 ≠ 1 := fun h => P.distinct (congrArg z h)

end Triple
end IU16410.Vec
