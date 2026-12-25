module
public import IU156CubeSpace
public import IU156LieEngel

/-! Theorem 15.6.1, p. 301. The characteristic-three Lie bracket on the
free coordinates, restricted functional space and one central field. -/
@[expose] public section
universe u
namespace IU.Root.Ch17.JointGroups.Boundary.Cube
noncomputable section

variable {K I : Type u} [Field K] [LinearOrder I] (f : I → I → Bool)

def op (a b : Body K f) : Body K f :=
  (0, (2 : K) • contraction f a.1 b.1, a.2.1.val b.1 - b.2.1.val a.1)

theorem left_triple (a b c : Body K f) :
    op f (op f a b) c = (0,0,(2 : K) * T f a.1 b.1 c.1) := by
  simp [op,form_apply]

theorem right_triple (a b c : Body K f) :
    op f a (op f b c) = (0,0,-((2 : K) * T f a.1 b.1 c.1)) := by
  rw [T_cyc f a.1 b.1 c.1]
  simp [op,form_apply]

theorem op_add (a b c : Body K f) : op f (a+b) c = op f a c + op f b c := by
  simp only [op, Prod.fst_add,Prod.snd_add,contraction_add_left,smul_add,Submodule.coe_add,
    LinearMap.add_apply,map_add,Prod.mk_add_mk,add_zero]
  congr 2
  abel

theorem add_op (a b c : Body K f) : op f a (b+c) = op f a b + op f a c := by
  simp only [op, Prod.fst_add,Prod.snd_add,contraction_add_right,smul_add,Submodule.coe_add,
    LinearMap.add_apply,map_add,Prod.mk_add_mk,add_zero]
  congr 2
  abel

theorem op_smul (t : K) (a b : Body K f) : op f a (t • b) = t • op f a b := by
  simp only [op, Prod.smul_fst,Prod.smul_snd,contraction_smul_right,Submodule.coe_smul_of_tower,
    LinearMap.smul_apply,map_smul,Prod.smul_mk,smul_zero,smul_sub]
  rw [smul_comm (2 : K) t]

variable [CharP K 3]

/-- Jacobi reduces to the vanishing of three copies of the alternating form. -/
theorem jacobi (a b c : Body K f) :
    op f a (op f b c) = op f (op f a b) c + op f b (op f a c) := by
  rw [right_triple,left_triple,right_triple,T_flip f b.1 a.1 c.1,mul_neg,neg_neg]
  simp only [Prod.mk_add_mk,add_zero]
  rw [← two_mul ((2:K) * _),two_eq_neg_one,neg_one_mul,neg_one_mul]

instance cubeLieRing : LieRing (Body K f) where
  bracket := op f
  add_lie := op_add f
  lie_add := add_op f
  lie_self a := by simp [op]
  leibniz_lie := jacobi f

instance cubeLieAlgebra : LieAlgebra K (Body K f) where
  lie_smul := op_smul f

theorem lie_eq (a b : Body K f) : ⁅a,b⁆ = op f a b := rfl

theorem engel : LieEngel.Engel (Body K f) := by
  intro a b
  rw [lie_eq,lie_eq,left_triple,T_cyc,T_same,mul_zero]
  rfl

theorem fourfold (a b c d : Body K f) : ⁅⁅⁅a,b⁆,c⁆,d⁆ = 0 :=
  LieEngel.class_three (engel f) a b c d

def hat (v : V K I) : Body K f := (v,0,0)
def pure (l : R K f) : Body K f := (0,l,0)

theorem hat_bracket (u v : V K I) :
    ⁅hat f u,hat f v⁆ = pure f ((2 : K) • contraction f u v) := by
  rw [lie_eq]
  simp [op,hat,pure]

theorem nonzero_triple (β : I) :
    ⁅⁅hat f (X (unit K (.A β))),hat f (Y (unit K (.A β)))⁆,hat f (control K β)⁆ ≠ 0 := by
  intro h
  rw [lie_eq,lie_eq,left_triple] at h
  have e := congrArg (fun a : Body K f => a.2.2) h
  let t := unit K (.A β)
  change (2 : K) * form f (X t) (Y t) (control K β) = 0 at e
  rw [form_xy,show (control K β).1 = Finsupp.single β 1 from rfl,matrices_basis,
    matrix_apply,B_apply] at e
  have hp : p K t = 0 := by simp [p,t,unit]
  have hq : q K f β t = 1 := by simp [t,q_unit,inactive]
  simp only [hp,hq,mul_zero,zero_sub,mul_neg,mul_one,neg_eq_zero] at e
  exact two_ne K e

#print axioms cubeLieAlgebra
#print axioms engel
#print axioms fourfold
#print axioms nonzero_triple
end
end IU.Root.Ch17.JointGroups.Boundary.Cube
