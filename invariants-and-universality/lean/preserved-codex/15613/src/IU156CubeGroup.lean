module
public import IU156CubeSpace

/-! Theorem 15.6.1, p. 301. Integrating the alternating form in
characteristic three. The middle coordinate is the specified span R. -/
@[expose] public section
open scoped Classical Cardinal
universe u
namespace IU.Root.Ch17.JointGroups.Boundary.Cube
noncomputable section

variable {K I : Type u} [Field K] [LinearOrder I] (f : I → I → Bool)

def correction (u v : V K I) := F f (v-u) u v

theorem correction_symm (u v : V K I) : correction f u v = correction f v u := by
  simp only [correction,F,Prod.fst_sub,map_sub,LinearMap.sub_apply]
  abel

theorem correction_zero_left (u : V K I) : correction f 0 u = 0 := by
  simp [correction,F]

theorem correction_zero_right (u : V K I) : correction f u 0 = 0 := by
  simp [correction,F]

theorem correction_neg (u : V K I) : correction f (-u) u = 0 := by
  simp [correction,F]

variable [CharP K 3]

theorem add_three (a : K) : a + a + a = 0 := by
  rw [← two_mul, two_eq_neg_one, neg_one_mul, neg_add_cancel]

theorem correction_identity (u v w : V K I) :
    correction f u v + correction f (u+v) w - correction f v w - correction f u (v+w) =
      -T f u v w := by
  calc
    _ = -T f u v w - (F f v u w + F f v u w + F f v u w) := by
      simp only [correction,T,F,Prod.fst_sub,Prod.fst_add,Prod.snd_add,
        map_sub,map_add,LinearMap.sub_apply,LinearMap.add_apply]
      abel
    _ = _ := by rw [add_three,sub_zero]

structure Element (K : Type u) [Field K] {I : Type u} [LinearOrder I] (f : I → I → Bool) where
  vec : V K I
  lin : R K f
  scalar : K

namespace Element

def times (x y : Element K f) : Element K f :=
  ⟨x.vec + y.vec, x.lin + y.lin + contraction f x.vec y.vec,
    x.scalar + y.scalar + x.lin.val y.vec + correction f x.vec y.vec⟩

def inverse (x : Element K f) : Element K f :=
  ⟨-x.vec, -x.lin, -x.scalar + x.lin.val x.vec⟩

theorem times_assoc (x y z : Element K f) :
    times f (times f x y) z = times f x (times f y z) := by
  simp only [times, Element.mk.injEq, contraction_add_left, contraction_add_right,
    Submodule.coe_add, contraction_val, LinearMap.add_apply, form_apply, map_add]
  refine ⟨add_assoc _ _ _, by abel, ?_⟩
  have h := correction_identity f x.vec y.vec z.vec
  rw [show T f x.vec y.vec z.vec =
    -(correction f x.vec y.vec + correction f (x.vec + y.vec) z.vec -
      correction f y.vec z.vec - correction f x.vec (y.vec + z.vec)) by rw [h,neg_neg]]
  abel

instance : Group (Element K f) where
  one := ⟨0,0,0⟩
  mul := times f
  inv := inverse f
  mul_assoc := times_assoc f
  one_mul x := by
    change times f ⟨0,0,0⟩ x = x
    simp [times,correction_zero_left]
  mul_one x := by
    change times f x ⟨0,0,0⟩ = x
    simp [times,correction_zero_right]
  inv_mul_cancel x := by
    change times f (inverse f x) x = ⟨0,0,0⟩
    have h : contraction f (-x.vec) x.vec = 0 := by
      apply Subtype.ext
      rw [contraction_val,form_flip,← neg_one_smul K x.vec,form_smul_right]
      simp
    simp only [times,inverse,neg_add_cancel,h,add_zero,correction_neg,Submodule.coe_neg,
      LinearMap.neg_apply,Element.mk.injEq,true_and]
    abel_nf
    simp

variable {f}

theorem mul_formula (x y : Element K f) : x * y = times f x y := rfl

theorem power_three (x : Element K f) : x ^ (3 : ℕ) = 1 := by
  have hv : x.vec + x.vec = -x.vec := by rw [← two_smul K,two_eq_neg_one,neg_one_smul]
  have hl : x.lin + x.lin = -x.lin := by
    apply Subtype.ext
    change x.lin.val + x.lin.val = -x.lin.val
    rw [← two_smul K,two_eq_neg_one,neg_one_smul]
  have hx : x*x = x⁻¹ := by
    change times f x x = inverse f x
    have h : x.scalar + x.scalar = -x.scalar := eq_neg_of_add_eq_zero_left (add_three _)
    simp [times,inverse,hv,hl,h,correction,F]
  rw [pow_succ,pow_two,hx,inv_mul_cancel]

end Element
#print axioms correction_identity
#print axioms Element.power_three
end
end IU.Root.Ch17.JointGroups.Boundary.Cube
