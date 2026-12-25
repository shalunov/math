module
public import IU156CubeGroup
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Tactic.Group

@[expose] public section
open scoped Cardinal commutatorElement
universe u
namespace IU.Root.Ch17.JointGroups.Boundary.Cube.Element
noncomputable section
variable {K I : Type u} [Field K] [CharP K 3] [LinearOrder I] {f : I → I → Bool}

/-- The convention local to p. 301. -/
def rightComm (x y : Element K f) := x⁻¹ * y⁻¹ * x * y

theorem comm_eq (x y : Element K f) :
    rightComm x y =
      ⟨0,(2 : K) • contraction f x.vec y.vec,x.lin.val y.vec - y.lin.val x.vec⟩ := by
  apply mul_left_cancel (a := y*x)
  rw [show y*x*rightComm x y = x*y by unfold rightComm; group]
  have h : contraction f y.vec x.vec = - contraction f x.vec y.vec :=
    Subtype.ext (form_flip f y.vec x.vec)
  simp only [mul_formula,times,Element.mk.injEq,contraction_zero_right,correction_zero_right,
    map_zero,add_zero,h,correction_symm f y.vec x.vec,two_smul]
  exact ⟨add_comm _ _,by abel,by abel⟩

theorem triple_eq (x y z : Element K f) :
    rightComm (rightComm x y) z = ⟨0,0,2 * T f x.vec y.vec z.vec⟩ := by
  rw [comm_eq,comm_eq]
  simp [form_apply]

theorem fourfold (x y z w : Element K f) :
    rightComm (rightComm (rightComm x y) z) w = 1 := by
  rw [triple_eq x y z,comm_eq]
  simp
  rfl

theorem repeated (x y : Element K f) : rightComm (rightComm x y) y = 1 := by
  rw [triple_eq,T_cyc,T_same,mul_zero]
  rfl

theorem to_mathlib (x y : Element K f) : ⁅x,y⁆ = rightComm x⁻¹ y⁻¹ := by
  simp only [commutatorElement_def,rightComm,inv_inv]

theorem triple_mathlib (x y z : Element K f) :
    ⁅⁅x,y⁆,z⁆ = ⟨0,0,2 * T f x.vec y.vec z.vec⟩ := by
  rw [to_mathlib,to_mathlib,comm_eq,comm_eq]
  change (Element.mk 0 ((2 : K) • contraction f (-0) (-z.vec))
    ((-((2 : K) • contraction f (-x.vec) (-y.vec))).val (-z.vec) -
      (-z.lin).val (-0)) : Element K f) = _
  have he : form f (-x.vec) (-y.vec) = form f x.vec y.vec := by
    rw [← neg_one_smul K x.vec,← neg_one_smul K y.vec,form_smul_left,form_smul_right]
    rw [← mul_smul,neg_mul_neg,one_mul,one_smul]
  simp [he,← form_apply]

theorem fourfold_mathlib (x y z w : Element K f) : ⁅⁅⁅x,y⁆,z⁆,w⁆ = 1 := by
  rw [triple_mathlib x y z,to_mathlib,comm_eq]
  change (Element.mk 0 ((2 : K) • contraction f (-0) (-w.vec))
    ((-(0 : R K f)).val (-w.vec) - (-w.lin).val (-0)) : Element K f) = _
  simp
  rfl

theorem repeated_mathlib (x y : Element K f) : ⁅⁅x,y⁆,y⁆ = 1 := by
  rw [triple_mathlib,T_cyc,T_same,mul_zero]
  rfl

variable (f)
def hat (v : V K I) : Element K f := ⟨v,0,0⟩

theorem conjugate (u v : V K I) :
    (hat f v)⁻¹ * hat f u * hat f v = ⟨u,(2 : K) • contraction f u v,0⟩ := by
  rw [show (hat f v)⁻¹ * hat f u * hat f v = hat f u * rightComm (hat f u) (hat f v)
      by unfold rightComm; group, comm_eq,mul_formula]
  simp [times,hat,correction_zero_right]

theorem nonzero_triple (K : Type u) [Field K] [CharP K 3] (i : I) :
    ∃ a b c : Element K f, ⁅⁅a,b⁆,c⁆ ≠ 1 := by
  let t := unit K (Role.A i)
  refine ⟨hat f (X t),hat f (Y t),hat f (control K i),?_⟩
  rw [triple_mathlib]
  intro h
  have e : (2 : K) * form f (X t) (Y t) (control K i) = 0 := congrArg scalar h
  rw [form_xy,control,matrices_basis,matrix_apply,q_unit] at e
  have hp : p K t = 0 := by simp [t,p,unit]
  simp [inactive,B_apply,hp,two_ne] at e

omit [CharP K 3] in
theorem group_card {c : Cardinal.{u}} (hc : ℵ₀ ≤ c) (hK : Cardinal.mk K ≤ c)
    (f : IntervalOrdinal c → IntervalOrdinal c → Bool) :
    Cardinal.mk (Element K f) = c := by
  let e : Element K f ≃ Body K f :=
    ⟨fun x => (x.vec,x.lin,x.scalar),fun x => ⟨x.1,x.2.1,x.2.2⟩,fun _ => rfl,fun _ => rfl⟩
  refine le_antisymm ((Cardinal.mk_congr e).trans_le (body_card hc hK f)) ?_
  have hi : Function.Injective (fun i => hat f (control K i)) := by
    intro i j h
    have h' : (Finsupp.single i (1 : K)) = Finsupp.single j 1 :=
      congrArg (fun x : Element K f => x.vec.1) h
    by_contra hn
    have hh := DFunLike.congr_fun h' i
    simp [hn] at hh
  exact (Cardinal.mk_ord_toType c).symm.trans_le (Cardinal.mk_le_of_injective hi)

#print axioms comm_eq
#print axioms nonzero_triple
#print axioms repeated_mathlib
#print axioms fourfold_mathlib
#print axioms group_card
end
end IU.Root.Ch17.JointGroups.Boundary.Cube.Element
