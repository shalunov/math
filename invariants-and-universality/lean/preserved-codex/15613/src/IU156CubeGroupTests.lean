module
public import IU156CubeCommutators
public import Mathlib.Data.Fin.VecNotation

/-! Theorem 15.6.1, pp. 300–301. Conjugating a commuting pair of
products cannot yield a noncommuting pair. -/
@[expose] public section
universe u
namespace IU.Root.Ch17.JointGroups.Boundary.Cube.Element
noncomputable section
variable {G H : Type u} [Group G] [Group H]

def phi (b : Bool) (x y : Fin 13 → G) : Prop :=
  match b with
  | false => (y 12)⁻¹ * x 0 * y 12 = x 2 ∧ (y 12)⁻¹ * x 1 * y 12 = x 3
  | true => ((x 12)⁻¹ * y 4 * x 12 = y 6 ∧ (x 12)⁻¹ * y 5 * x 12 = y 7) ∧
            ((x 12)⁻¹ * y 8 * x 12 = y 10 ∧ (x 12)⁻¹ * y 9 * x 12 = y 11)

def psi (a c d : Fin 13 → G) : Prop :=
  Commute (a 0 * c 4 * d 8) (a 1 * c 5 * d 9) ∧
  ¬ Commute (a 2 * c 6 * d 10) (a 3 * c 7 * d 11)

theorem exclusion (G : Type u) [Group G] : IntervalExclusion (phi (G := G)) psi := by
  intro a b c d ha hc hd h
  have e := congrArg (MulAut.conj (b 12)).symm h.1.eq
  simp only [map_mul,MulAut.conj_symm_apply,ha.1,ha.2,hc.1.1,hc.1.2,hd.2.1,hd.2.2] at e
  exact h.2 e

theorem phi_map (m : G →* H) (b : Bool) (x y : Fin 13 → G)
    (h : phi b x y) : phi b (m ∘ x) (m ∘ y) := by
  cases b <;> simp only [phi,Function.comp_apply,← map_inv,← map_mul] at *
  · exact ⟨congrArg m h.1,congrArg m h.2⟩
  · exact ⟨⟨congrArg m h.1.1,congrArg m h.1.2⟩,⟨congrArg m h.2.1,congrArg m h.2.2⟩⟩

theorem psi_map (m : G →* H) (hm : Function.Injective m)
    (x y z : Fin 13 → G) (h : psi x y z) : psi (m ∘ x) (m ∘ y) (m ∘ z) := by
  simpa only [psi,Commute,SemiconjBy,Function.comp_apply,← map_mul,hm.eq_iff] using h

variable {K I : Type u} [Field K] [CharP K 3] [LinearOrder I] (f : I → I → Bool)

def x (t : E K I) : Element K f := hat f (X t)
def y (t : E K I) : Element K f := hat f (Y t)
def x' (t : E K I) : Element K f := ⟨X t,primeX f t,0⟩
def y' (t : E K I) : Element K f := ⟨Y t,primeY f t,0⟩

omit [CharP K 3] in
theorem contractX (s t : E K I) : contraction f (X s) (X t) = 0 := by
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  simp [form_apply,T,F,X]

omit [CharP K 3] in
theorem contractY (s t : E K I) : contraction f (Y s) (Y t) = 0 := by
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  simp [form_apply,T,F,Y]

theorem x_add (t s : E K I) : x f (t+s) = x f t * x f s := by
  rw [mul_formula]
  simp only [times,x,hat,contractX,add_zero]
  simp [correction,F,X,Prod.mk_add_mk]

theorem y_add (t s : E K I) : y f (t+s) = y f t * y f s := by
  rw [mul_formula]
  simp only [times,y,hat,contractY,add_zero]
  simp [correction,F,Y,Prod.mk_add_mk]

theorem x'_add (t s : E K I) : x' f (t+s) = x' f t * x' f s := by
  rw [mul_formula]
  simp only [times,x',contractX,add_zero,primeX_add]
  simp [correction,F,X,Prod.mk_add_mk,markX_apply]

theorem y'_add (t s : E K I) : y' f (t+s) = y' f t * y' f s := by
  rw [mul_formula]
  simp only [times,y',contractY,add_zero,primeY_add]
  simp [correction,F,Y,Prod.mk_add_mk,markY_apply]

theorem tasks (K : Type u) [Field K] [CharP K 3] {β : I} {a : Role I} (ha : ¬inactive f β a) :
    (hat f (control K β))⁻¹ * x f (unit K a) * hat f (control K β) = x' f (unit K a) ∧
    (hat f (control K β))⁻¹ * y f (unit K a) * hat f (control K β) = y' f (unit K a) := by
  unfold x x' y y'
  rw [conjugate,conjugate]
  exact ⟨congrArg (fun l => Element.mk _ l _) (Subtype.ext (taskX (K := K) f ha)),
    congrArg (fun l => Element.mk _ l _) (Subtype.ext (taskY (K := K) f ha))⟩

theorem zero_test (K : Type u) [Field K] [CharP K 3] {i j k : I} (hij : i < j)
    (hz : ∀ t ∈ Set.Icc i j, f t k = false) :
    Commute (x f (z K i j k)) (y f (z K i j k)) := by
  have h : contraction f (X (z K i j k)) (Y (z K i j k)) = 0 :=
    Subtype.ext (form_z f hij hz)
  have he : rightComm (x f (z K i j k)) (y f (z K i j k)) = 1 := by
    rw [comm_eq]
    simp [x,y,hat,h]
    rfl
  unfold rightComm at he
  rw [← mul_inv_rev, mul_assoc, inv_mul_eq_one] at he
  exact he.symm

theorem nonzero_test (K : Type u) [Field K] [CharP K 3] (i j k : I) :
    ¬Commute (x' f (z K i j k)) (y' f (z K i j k)) := by
  intro h
  have h' : rightComm (x' f (z K i j k)) (y' f (z K i j k)) = 1 := by
    rw [rightComm,← mul_inv_rev,mul_assoc,h.eq,inv_mul_cancel]
  rw [comm_eq] at h'
  have e := congrArg scalar h'
  change markX (z K i j k) (Y (z K i j k)) - markY (z K i j k) (X (z K i j k)) = 0 at e
  rw [markX_apply, markY_apply,sub_neg_eq_add,show (X (z K i j k)).2.1 = z K i j k from rfl,
    show (Y (z K i j k)).2.2 = z K i j k from rfl,B_z,one_add_one_eq_two] at e
  exact two_ne K e

def tuple (K : Type u) [Field K] (i : I) : Fin 13 → Element K f :=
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
end IU.Root.Ch17.JointGroups.Boundary.Cube.Element
