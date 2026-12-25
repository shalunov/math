module
public import IU156CubeMatrices
public import Mathlib.Algebra.Module.Prod

/-! Theorem 15.6.1, p. 301. The common alternating trilinear form and
its contractions, computed on all vectors of the three free summands. -/
@[expose] public section
open scoped Classical
universe u
namespace IU.Root.Ch17.JointGroups.Boundary.Cube
noncomputable section

variable {K I : Type u} [Field K] [LinearOrder I] (f : I → I → Bool)

def F (u v w : V K I) : K :=
  matrices K f u.1 v.2.1 w.2.2 - matrices K f u.1 w.2.1 v.2.2

def T (u v w : V K I) : K := F f u v w + F f v w u + F f w u v

theorem T_cyc (u v w : V K I) : T f u v w = T f v w u := by
  unfold T
  abel

theorem T_flip (u v w : V K I) : T f u v w = - T f v u w := by
  unfold T F
  abel

theorem T_same (u w : V K I) : T f u u w = 0 := by
  unfold T F
  abel

theorem T_add (u v w a : V K I) : T f u v (w + a) = T f u v w + T f u v a := by
  simp only [T,F,Prod.fst_add,Prod.snd_add,map_add,LinearMap.add_apply]
  abel

theorem T_smul (u v w : V K I) (a : K) : T f u v (a • w) = a • T f u v w := by
  simp only [T,F,Prod.smul_fst,Prod.smul_snd,map_smul,LinearMap.smul_apply,smul_add,smul_sub]

abbrev Dual (K I : Type u) [Field K] := V K I →ₗ[K] K

def form (u v : V K I) : Dual K I where
  toFun := T f u v
  map_add' := T_add f u v
  map_smul' a w := T_smul f u v w a

theorem form_apply (u v w : V K I) : form f u v w = T f u v w := rfl

theorem form_flip (u v : V K I) : form f u v = - form f v u :=
  LinearMap.ext (T_flip f u v)

@[simp] theorem form_same (u : V K I) : form f u u = 0 := LinearMap.ext (T_same f u)

theorem form_add_left (u v w : V K I) : form f (u + v) w = form f u w + form f v w := by
  apply LinearMap.ext
  intro a
  simp only [LinearMap.add_apply,form_apply]
  rw [T_cyc f (u + v),T_add,T_cyc f u,T_cyc f v]

theorem form_add_right (u v w : V K I) : form f u (v + w) = form f u v + form f u w := by
  rw [form_flip,form_add_left,neg_add,← form_flip,← form_flip]

theorem form_smul_left (u v : V K I) (a : K) : form f (a • u) v = a • form f u v := by
  apply LinearMap.ext
  intro w
  simp only [LinearMap.smul_apply,form_apply]
  rw [T_cyc f (a • u),T_smul,T_cyc f u]

theorem form_smul_right (u v : V K I) (a : K) : form f u (a • v) = a • form f u v := by
  rw [form_flip,form_smul_left,form_flip f u v,smul_neg]

@[simp] theorem form_zero_left (v : V K I) : form f 0 v = 0 := by
  simpa using form_smul_left f v v 0

@[simp] theorem form_zero_right (v : V K I) : form f v 0 = 0 := by
  rw [form_flip,form_zero_left,neg_zero]

def X (t : E K I) : V K I := (0,t,0)
def Y (t : E K I) : V K I := (0,0,t)
def control (K : Type u) [Field K] (β : I) : V K I := (Finsupp.single β 1,0,0)

theorem form_x_control (t : E K I) (β : I) (w : V K I) :
    form f (X t) (control K β) w = - matrix K f β t w.2.2 := by
  simp [form_apply,T,F,X,control,matrices_basis]

theorem form_y_control (t : E K I) (β : I) (w : V K I) :
    form f (Y t) (control K β) w = matrix K f β w.2.1 t := by
  simp [form_apply,T,F,Y,control,matrices_basis]

theorem form_xy (t s : E K I) (w : V K I) :
    form f (X t) (Y s) w = matrices K f w.1 t s := by
  simp [form_apply,T,F,X,Y]

theorem form_z [CharP K 3] {i j k : I} (hij : i < j)
    (hz : ∀ t ∈ Set.Icc i j, f t k = false) :
    form f (X (z K i j k)) (Y (z K i j k)) = 0 := by
  apply LinearMap.ext
  intro w
  rw [form_xy,matrices_z K f hij hz]
  rfl

/-- The two extra functionals used in the marks. -/
def pX (K I : Type u) [Field K] : Dual K I where
  toFun w := p K w.2.1
  map_add' u v := map_add (p K) u.2.1 v.2.1
  map_smul' a u := map_smul (p K) a u.2.1

def pY (K I : Type u) [Field K] : Dual K I where
  toFun w := p K w.2.2
  map_add' u v := map_add (p K) u.2.2 v.2.2
  map_smul' a u := map_smul (p K) a u.2.2

def markX (t : E K I) : Dual K I := p K t • pY K I
def markY (t : E K I) : Dual K I := -(p K t • pX K I)

omit [LinearOrder I] in
theorem markX_apply (t : E K I) (w : V K I) : markX t w = B K t w.2.2 := rfl

omit [LinearOrder I] in
theorem markY_apply (t : E K I) (w : V K I) : markY t w = -B K w.2.1 t := by
  change -(p K t * p K w.2.1) = _
  rw [B_apply,mul_comm]

theorem taskX [CharP K 3] {β : I} {a : Role I} (ha : ¬inactive f β a) :
    (2 : K) • form f (X (unit K a)) (control K β) = markX (unit K a) := by
  apply LinearMap.ext
  intro w
  rw [LinearMap.smul_apply,form_x_control,row K f ha,markX_apply,two_eq_neg_one,neg_one_smul,neg_neg]

theorem taskY [CharP K 3] {β : I} {a : Role I} (ha : ¬inactive f β a) :
    (2 : K) • form f (Y (unit K a)) (control K β) = markY (unit K a) := by
  apply LinearMap.ext
  intro w
  rw [LinearMap.smul_apply,form_y_control,col K f ha,markY_apply,two_eq_neg_one,neg_one_smul]

#print axioms taskX
#print axioms taskY
#print axioms form_z
end
end IU.Root.Ch17.JointGroups.Boundary.Cube
