import RelayIndexSigns
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}
variable {O' : IU11121.Forcing.Order V.toSets} {M' : Presentation O'}
variable {liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj}
variable {goBack : ∀ {G : Set V.obj}, Generic O G → Set V.obj}

def tack {α : Type} {n : Nat} (s : Nat → α) (v : Fin n → α) (i : Nat) :=
  if h : i < n then v ⟨i,h⟩ else s (i - n)

theorem tack_map {α β : Type} (f : α → β) {n : Nat} (s : Nat → α) (v : Fin n → α) :
    f ∘ tack s v = tack (f ∘ s) (f ∘ v) := by
  funext i
  simp only [Function.comp_apply,tack]
  split <;> rfl

theorem tack_empty {α : Type} (s : Nat → α) (v : Fin 0 → α) :
    tack s v = s := by
  funext i
  simp [tack]

theorem tack_step {α : Type} {n : Nat} (s : Nat → α) (v : Fin n → α) (x : α) :
    tack s (Fin.cons x v) = push x (tack s v) := by
  funext i
  cases i with
  | zero => simp [tack,push]
  | succ i =>
    change tack s (Fin.cons x v) (i+1) = tack s v i
    unfold tack
    by_cases h : i < n
    · rw [dite_eq_left (Nat.succ_lt_succ h),dite_eq_left h]
      exact Fin.cons_succ _ _ ⟨i,h⟩
    rw [dite_eq_right (mt Nat.lt_of_succ_lt_succ h),dite_eq_right h,Nat.succ_sub_succ]

theorem Recordable.allTuples {n : Nat} {U : (Nat → V.obj) → (Fin n → V.obj) → Prop}
    (h : ∀ (ρ : Nat → Nat) (κ : Fin n → Nat), Recordable V (fun s => U (s ∘ ρ) (s ∘ κ))) :
    Recordable V (fun s => ∀ k, U s k) := by
  apply (Recordable.tuple (U := fun s k => ¬ U s k) (fun i j => (h i j).neg)).neg.congr
  intro s
  exact not_exists_not

theorem Recordable.row (V : ZFCModel.{0}) (f i j : Nat) :
    Recordable V (fun s => rowOf V (s f) (s i) (s j)) := by
  unfold rowOf
  apply Recordable.some
  exact (Recordable.atPair V _ _ _).both (Recordable.atom V _ _)

end IU13B2.Dyadic.InternalTree.Loom
