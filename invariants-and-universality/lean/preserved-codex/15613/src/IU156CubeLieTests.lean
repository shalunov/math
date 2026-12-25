module
public import IU156CubeLie
public import Mathlib.Data.Fin.VecNotation

/-! Theorem 15.6.1, pp. 300–301. Lie-ring interval tests for the cube.
The tuples store four entries for A, C, W in turn, then the control.
Within each block the order is x, y, x', y'. -/
@[expose] public section
universe u
namespace IU.Root.Ch17.JointGroups.Boundary.Cube
noncomputable section

variable {G H : Type u} [LieRing G] [LieRing H]

def phi (b : Bool) (x y : Fin 13 → G) : Prop :=
  match b with
  | false => ⁅x 0,y 12⁆ = x 2 ∧ ⁅x 1,y 12⁆ = x 3
  | true => (⁅y 4,x 12⁆ = y 6 ∧ ⁅y 5,x 12⁆ = y 7) ∧
            (⁅y 8,x 12⁆ = y 10 ∧ ⁅y 9,x 12⁆ = y 11)

def psi (a c d : Fin 13 → G) : Prop :=
  ⁅a 0 + c 4 + d 8, a 1 + c 5 + d 9⁆ = 0 ∧
  ⁅a 2 + c 6 + d 10, a 1 + c 5 + d 9⁆ + ⁅a 0 + c 4 + d 8, a 3 + c 7 + d 11⁆ ≠ 0

/-- Acting by a common right control is a derivation. -/
theorem right_rule (x y b : G) : ⁅⁅x,y⁆,b⁆ = ⁅⁅x,b⁆,y⁆ + ⁅x,⁅y,b⁆⁆ := by
  rw [lie_lie,← lie_skew ⁅x,b⁆ y,sub_eq_add_neg,add_comm]

theorem exclusion (G : Type u) [LieRing G] : IntervalExclusion (phi (G := G)) psi := by
  intro a b c d ha hc hd h
  have e := right_rule (a 0 + c 4 + d 8) (a 1 + c 5 + d 9) (b 12)
  rw [h.1,zero_lie,add_lie _ (d 8),add_lie _ (c 4),
    add_lie _ (d 9),add_lie _ (c 5),ha.1,ha.2,hc.1.1,hc.1.2,hd.2.1,hd.2.2] at e
  exact h.2 e.symm

theorem phi_map (m : G →+ H) (hm : Function.Injective m)
    (hl : ∀ x y, m ⁅x,y⁆ = ⁅m x,m y⁆)
    (b : Bool) (x y : Fin 13 → G) : phi b (m ∘ x) (m ∘ y) ↔ phi b x y := by
  cases b <;> simp only [phi,Function.comp_apply,← hl,hm.eq_iff]

theorem psi_map (m : G →+ H) (hm : Function.Injective m)
    (hl : ∀ x y, m ⁅x,y⁆ = ⁅m x,m y⁆)
    (x y z : Fin 13 → G) : psi (m ∘ x) (m ∘ y) (m ∘ z) ↔ psi x y z := by
  have hz (x : G) : m x = 0 ↔ x = 0 := by rw [← map_zero m,hm.eq_iff]
  simp only [psi,Function.comp_apply,← map_add,← hl,hz,ne_eq]

variable {K I : Type u} [Field K] [CharP K 3] [LinearOrder I] (f : I → I → Bool)

def x (t : E K I) : Body K f := hat f (X t)
def y (t : E K I) : Body K f := hat f (Y t)
def x' (t : E K I) : Body K f := pure f (primeX f t)
def y' (t : E K I) : Body K f := pure f (primeY f t)

omit [CharP K 3] in
theorem x_add (t s : E K I) : x f (t+s) = x f t + x f s := by
  simp [x,hat,X,Prod.mk_add_mk]

omit [CharP K 3] in
theorem y_add (t s : E K I) : y f (t+s) = y f t + y f s := by
  simp [y,hat,Y,Prod.mk_add_mk]

omit [CharP K 3] in
theorem x'_add (t s : E K I) : x' f (t+s) = x' f t + x' f s := by
  simp [x',pure,primeX_add,Prod.mk_add_mk]

omit [CharP K 3] in
theorem y'_add (t s : E K I) : y' f (t+s) = y' f t + y' f s := by
  simp [y',pure,primeY_add,Prod.mk_add_mk]

theorem tasks (K : Type u) [Field K] [CharP K 3] {β : I} {a : Role I} (ha : ¬inactive f β a) :
    ⁅x f (unit K a),hat f (control K β)⁆ = x' f (unit K a) ∧
    ⁅y f (unit K a),hat f (control K β)⁆ = y' f (unit K a) := by
  unfold x x' y y'
  rw [hat_bracket,hat_bracket]
  exact ⟨congrArg (pure f) (Subtype.ext (taskX (K := K) f ha)),
    congrArg (pure f) (Subtype.ext (taskY (K := K) f ha))⟩

theorem zero_test (K : Type u) [Field K] [CharP K 3] {i j k : I} (hij : i < j)
    (hz : ∀ t ∈ Set.Icc i j, f t k = false) : ⁅x f (z K i j k),y f (z K i j k)⁆ = 0 := by
  have h : contraction f (X (z K i j k)) (Y (z K i j k)) = 0 :=
    Subtype.ext (form_z f hij hz)
  rw [x,y,hat_bracket,h,smul_zero]
  rfl

theorem discrepancy (t : E K I) :
    ⁅x' f t,y f t⁆ + ⁅x f t,y' f t⁆ = (0,0,2 * B K t t) := by
  rw [lie_eq,lie_eq]
  simp [op,x,y,x',y',hat,pure,markX_apply,markY_apply,X,Y,Prod.mk_add_mk,two_mul]

theorem nonzero_test (K : Type u) [Field K] [CharP K 3] (i j k : I) :
    ⁅x' f (z K i j k),y f (z K i j k)⁆ + ⁅x f (z K i j k),y' f (z K i j k)⁆ ≠ 0 := by
  rw [discrepancy,B_z,mul_one]
  intro h
  exact two_ne K (congrArg (fun u : Body K f => u.2.2) h)

def tuple (K : Type u) [Field K] (i : I) : Fin 13 → Body K f :=
  ![x f (unit K (.A i)),y f (unit K (.A i)),x' f (unit K (.A i)),y' f (unit K (.A i)),
    x f (unit K (.C i)),y f (unit K (.C i)),x' f (unit K (.C i)),y' f (unit K (.C i)),
    x f (unit K (.W i)),y f (unit K (.W i)),x' f (unit K (.W i)),y' f (unit K (.W i)),
    hat f (control K i)]

theorem realize (K : Type u) [Field K] [CharP K 3] :
    IntervalRealizes phi psi f (tuple f K) := by
  constructor
  · intro i j hij
    cases hb : f i j with
    | false => exact tasks f K (a := .A i) (β := j) hij.not_ge
    | true =>
      exact ⟨tasks f K (a := .C j) (β := i) hij.not_ge,
        tasks f K (a := .W j) (β := i) (by simp [inactive,hij.not_ge,hb])⟩
  · intro i j k hij _ hz
    have he := zero_test f K hij hz
    have hn := nonzero_test f K i j k
    simp only [z,x_add,y_add,x'_add,y'_add] at he hn
    exact ⟨he,hn⟩

#print axioms exclusion
#print axioms realize
end
end IU.Root.Ch17.JointGroups.Boundary.Cube
