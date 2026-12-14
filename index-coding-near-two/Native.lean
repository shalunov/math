module

public import JoinLower
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.EquivFin

/-! The join of the two incidence graphs. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 640000
noncomputable section
namespace Index
open Module
open scoped Classical
variable {F H K X E : Type*} [Field F] [Field H]
    [Field K] [AddCommGroup X] [Module K X] [AddCommGroup E] [Module K E] {d m n L b c : ℕ}

abbrev Bits (t : ℕ) := Fin t → ZMod 2

def Binary {I : Type*} (G : Graph I) (t ℓ : ℕ) :=
  ∃ C : (I → Bits t) → Bits ℓ, Valid G C

namespace Node
variable (i : Component F d n)

def put : packets F d ≃ₗ[F] i.val.X :=
  LinearEquiv.ofFinrankEq _ _ (by rw [show finrank F i.val.X = d from i.property];simp [packets])

end Node

theorem native_code (F : Type*) [Field F] [Finite F] (d n : ℕ) :
    ∃ C : (Component F d n → packets F d) → packets F n, Valid (component F d n) C := by
  letI : Fintype (Component F d n) := Fintype.ofFinite _
  let e (j : Component F d n) (x : packets F d) := (Node.put j x).val
  let C (x : Component F d n → packets F d) := ∑ j, e j (x j)
  refine ⟨C, ?_⟩
  intro i x y he h
  let r (j : Component F d n) := e j (x j) - e j (y j)
  have he' : ∑ j, r j = 0 := by
    change (∑ j, (e j (x j) - e j (y j))) = _
    rw [Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr he
  have hy : (∑ j ∈ Finset.univ.erase i, r j) ∈ i.val.Y := by
    apply Submodule.sum_mem
    intro j hj
    by_cases hg : (component F d n).knows i j
    · simp [r,h j hg]
    have hn : i.val.cross j.val := by
      by_contra! hn
      exact hg ⟨(Finset.mem_erase.mp hj).1.symm,hn⟩
    exact hn.2 (j.val.X.sub_mem (Node.put j (x j)).property (Node.put j (y j)).property)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at he'
  have hY : r i ∈ i.val.Y := by rw [eq_neg_of_add_eq_zero_left he'];exact i.val.Y.neg_mem hy
  have hX : r i ∈ i.val.X :=
    i.val.X.sub_mem (Node.put i (x i)).property (Node.put i (y i)).property
  have hZ := Submodule.disjoint_def.mp i.val.split.disjoint _ hX hY
  exact (Node.put i).injective (Subtype.ext (sub_eq_zero.mp hZ))

variable {I J : Type*}

theorem join_codes {G : Graph I} {H : Graph J} {A : Type*} [AddCommGroup A] {B : Type*}
    {C : (I → B) → A} {D : (J → B) → A} (hC : Valid G C) (hD : Valid H D) :
    Valid (G.join H) (fun x => C (x ∘ Sum.inl) + D (x ∘ Sum.inr)) := by
  rintro (i|i) x y he h
  · have eq : x ∘ Sum.inr = y ∘ Sum.inr := funext fun j => h (.inr j) trivial
    dsimp only at he
    rw [eq] at he
    exact hC i _ _ (add_right_cancel he) (fun j hj => h (.inl j) hj)
  · have eq : x ∘ Sum.inl = y ∘ Sum.inl := funext fun j => h (.inl j) trivial
    dsimp only at he
    rw [eq] at he
    exact hD i _ _ (add_left_cancel he) (fun j hj => h (.inr j) hj)

theorem repeat_code {G : Graph I} {A B : Type*} {C : (I → A) → B} (hC : Valid G C)
    {t ℓ r : ℕ} (f : Bits t ↪ (Fin r → A)) (g : (Fin r → B) ↪ Bits ℓ) : Binary G t ℓ := by
  refine ⟨fun x => g (fun k => C (fun i => f (x i) k)),?_⟩
  intro i x y he h
  apply f.injective
  funext k
  exact hC i _ _ (congrFun (g.injective he) k) (fun j hj => by rw [h j hj])

theorem join_binary {G : Graph I} {H : Graph J} {t ℓ : ℕ} :
    Binary G t ℓ → Binary H t ℓ → Binary (G.join H) t ℓ := by
  rintro ⟨_,hC⟩ ⟨_,hD⟩
  exact ⟨_,join_codes hC hD⟩

end Index
