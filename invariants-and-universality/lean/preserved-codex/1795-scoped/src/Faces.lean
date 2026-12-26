import FaceTest1794
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma

/-!
# Faces and the input from §17.9.4
A label belongs to a tagged deletion, with arbitrary dependence on every
remaining coordinate. There is no injectivity requirement on the labels.
-/
noncomputable section
namespace IU179
universe u
open Cardinal
open scoped Classical

abbrev Axes {n : ℕ} (X : Fin n → Type u) (i : ULift.{u} (Fin n)) := X i.down

abbrev liftTuple {n : ℕ} {X : Fin n → Type u} (x : ∀ i, X i) :
    IU1794.Tuple (Axes X) := fun i => x i.down

abbrev Face {n : ℕ} (X : Fin n → Type u) (i : Fin n) :=
  IU1794.Face (Axes X) (ULift.up i)

def erase {n : ℕ} {X : Fin n → Type u} (x : ∀ i, X i) (i : Fin n) : Face X i :=
  IU1794.dropFace (Axes X) (ULift.up i) (liftTuple x)

def MissingFaces (κ θ : Cardinal.{u}) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ X : Fin n → Type u, (∀ i, #(X i) ≤ θ) ∧
    ∀ (I : Type u), #I < 2 ^ κ → ∀ D : I → (Fin n → κ.out) → ℕ → Bool,
      ∃ A : (∀ i, X i) → ℕ → Bool, ∀ h : I, ∀ L : ∀ i, Face X i → κ.out,
        ¬ ∀ x, D h (fun i => L i (erase x i)) = A x

/-- Block m has arity m+2. This packages only the sets and arbitrary bits. -/
structure Tables where
  X : ∀ m : ℕ, Fin (m + 2) → Type u
  bit : ∀ m, (∀ i, X m i) → ℕ → Bool

theorem injectInto {α : Type u} {κ : Cardinal.{u}} (h : #α ≤ κ) :
    Nonempty (α ↪ κ.out) := (le_def _ _).mp (h.trans_eq (mk_out _).symm)

theorem countSigma {θ : Cardinal.{u}} (hθ : ℵ₀ ≤ θ) {α : Type} [Countable α]
    {β : α → Type u} (h : ∀ i, #(β i) ≤ θ) : #(Σ i, β i) ≤ θ := by
  let e := fun i => (injectInto (h i)).some
  let f : (Σ i, β i) → α × θ.out := fun x => (x.1, e x.1 x.2)
  have hf : Function.Injective f := by
    rintro ⟨i,x⟩ ⟨j,y⟩ he
    obtain ⟨rfl, he'⟩ := Prod.mk.inj he
    exact congrArg (Sigma.mk _) ((e _).injective he')
  refine (mk_le_of_injective hf).trans ?_
  rw [mk_prod, mk_out, lift_uzero]
  have ha : lift.{u} #α ≤ θ := (lift_le.mpr mk_le_aleph0).trans (lift_aleph0.le.trans hθ)
  exact (mul_le_mul' ha le_rfl).trans_eq (mul_eq_self hθ)

theorem finitePi {θ : Cardinal.{u}} (hθ : ℵ₀ ≤ θ) {α : Type u} [Finite α]
    {β : α → Type u} (h : ∀ i, #(β i) ≤ θ) : #(∀ i, β i) ≤ θ := by
  let _ := Fintype.ofFinite α
  let e := fun i => (injectInto (h i)).some
  let f : (∀ i, β i) → α → θ.out := fun x i => e i (x i)
  have hf : Function.Injective f := fun _ _ he => funext fun i =>
    (e i).injective (congrFun he i)
  refine (mk_le_of_injective hf).trans ?_
  rw [mk_arrow, mk_out, lift_id, mk_fintype, lift_natCast, power_natCast]
  exact power_nat_le hθ

namespace Tables
variable (T : Tables.{u})
abbrev Tuple (m : ℕ) := ∀ i, T.X m i
abbrev Coord := Σ z : ℕ × ℕ, Σ i, Face (T.X z.1) i

theorem card {θ : Cardinal.{u}} (hθ : ℵ₀ ≤ θ) (h : ∀ m i, #(T.X m i) ≤ θ) :
    #T.Coord ≤ θ :=
  countSigma hθ fun z => countSigma hθ fun _ => finitePi hθ fun j => h z.1 j.val.down

def tag (m k : ℕ) (i : Fin (m + 2)) (x : Face (T.X m) i) : T.Coord :=
  ⟨(m, k), i, x⟩

def point (m k : ℕ) (x : T.Tuple m) (i : Fin (m + 2)) : T.Coord :=
  T.tag m k i (erase x i)

theorem point_inj (m k : ℕ) (x : T.Tuple m) : Function.Injective (T.point m k x) := by
  intro i j he
  exact (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj he).2)).1

def row (m k : ℕ) (x : T.Tuple m) : Finset T.Coord :=
  Finset.univ.image (T.point m k x)

theorem row_card (m k : ℕ) (x : T.Tuple m) : (T.row m k x).card = m + 2 := by
  rw [row, Finset.card_image_of_injective _ (T.point_inj _ _ _), Finset.card_univ,
    Fintype.card_fin]

def weight (i : T.Coord) : ℕ := i.1.1 + 2

theorem row_weight (m k : ℕ) (x : T.Tuple m) (i : T.Coord) (hi : i ∈ T.row m k x) :
    T.weight i = m + 2 := by
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
  rfl

/-- A piece may be empty, a singleton, or part of a single unmarked row. -/
def allowed (s : Finset T.Coord) : Prop :=
  s.card ≤ 1 ∨ ∃ (m k : ℕ) (x : T.Tuple m), T.bit m x k = false ∧ s ⊆ T.row m k x

theorem down ⦃s t : Finset T.Coord⦄ (hs : s ⊆ t) (ht : T.allowed t) : T.allowed s := by
  rcases ht with hc | ⟨m,k,x,hx,h⟩
  · exact .inl ((Finset.card_le_card hs).trans hc)
  · exact .inr ⟨m,k,x,hx,hs.trans h⟩

theorem single (i : T.Coord) : T.allowed {i} := .inl (Finset.card_singleton i).le

theorem unmarked (m k : ℕ) (x : T.Tuple m) (hx : T.bit m x k = false) :
    T.allowed (T.row m k x) := .inr ⟨m,k,x,hx,Finset.Subset.refl _⟩

theorem point_eq {m k : ℕ} {x y : T.Tuple m} {i j : Fin (m+2)}
    (he : T.point m k x i = T.point m k y j) :
    erase x i = erase y i := by
  obtain ⟨rfl, h⟩ := Sigma.mk.inj (eq_of_heq (Sigma.mk.inj he).2)
  exact eq_of_heq h

/-- Two matching tagged deletions force equality of the whole tuple. -/
theorem marked (m k : ℕ) (x : T.Tuple m) (hx : T.bit m x k = true) :
    ∀ t, T.allowed t → (T.row m k x ∩ t).card ≤ 1 := by
  intro t ht
  rcases ht with hc | ⟨n,l,y,hy,ht⟩
  · exact (Finset.card_le_card Finset.inter_subset_right).trans hc
  apply Finset.card_le_one.mpr
  intro a ha b hb
  obtain ⟨ha,ha'⟩ := Finset.mem_inter.mp ha
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨i',_,hi⟩ := Finset.mem_image.mp (ht ha')
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sigma.mk.inj hi).1
  obtain ⟨hb,hb'⟩ := Finset.mem_inter.mp hb
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨j',_,hj⟩ := Finset.mem_image.mp (ht hb')
  have ne : liftTuple x ≠ liftTuple y := by
    intro he
    have he' : x = y := funext fun a => congrFun he (ULift.up a)
    subst y
    simp [hx] at hy
  have e := IU1794.shared_face ne (T.point_eq hi.symm) (T.point_eq hj.symm)
  exact congrArg (T.point _ _ _) (congrArg ULift.down e)

end Tables
end IU179
