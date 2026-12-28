import RelayReachTuple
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

def reachBound (V : ZFCModel.{0}) (n : Nat) (W : (Nat → V.obj) → Prop)
    (F i b : V.obj) (s : Nat → V.obj) :=
  ∀ v : Fin n → V.obj, (∀ j, rowOf V F i (v j)) →
    (∃ x, V.mem x (C V) ∧ W (push x (tack s v))) →
      ∃ x, rowOf V F b x ∧ W (push x (tack s v))

theorem Recordable.pushed {W : (Nat → V.obj) → Prop} (h : Recordable V W)
    {n : Nat} (ρ : Nat → Nat) (κ : Fin n → Nat) (x : Nat) :
    Recordable V (fun s => W (push (s x) (tack (s ∘ ρ) (s ∘ κ)))) := by
  apply (h.withIndex (push x (tack ρ κ))).congr
  intro s
  have e : s ∘ push x (tack ρ κ) = push (s x) (tack (s ∘ ρ) (s ∘ κ)) := by
    rw [←tack_map]
    funext i
    cases i <;> rfl
  rw [e]

theorem Recordable.reachesTest {W : (Nat → V.obj) → Prop} (h : Recordable V W)
    (n : Nat) (F i b : Nat) (σ : Nat → Nat) :
    Recordable V (fun s => reachBound V n W (s F) (s i) (s b) (s ∘ σ)) := by
  unfold reachBound
  apply Recordable.allTuples
  intro ρ κ
  apply Recordable.imp
  · exact record_fin (fun j => Recordable.row V (ρ F) (ρ i) (κ j))
  apply Recordable.imp
  · apply Recordable.some
    apply Recordable.both (Recordable.real V 0)
    exact h.pushed (fun j => ρ (σ j) + 1) (fun j => κ j + 1) 0
  apply Recordable.some
  apply Recordable.both (Recordable.row V (ρ F + 1) (ρ b + 1) 0)
  exact h.pushed (fun j => ρ (σ j) + 1) (fun j => κ j + 1) 0

theorem tack_last {α : Type} {n : Nat} (s : Nat → α) (v : Fin (n+1) → α) :
    tack s v = tack (push (v (Fin.last n)) s) (fun i : Fin n => v i.castSucc) := by
  funext i
  unfold tack
  by_cases h : i < n
  · rw [dite_eq_left (Nat.lt_succ_of_lt h),dite_eq_left h]
    rfl
  rw [dite_eq_right h]
  by_cases e : i = n
  · subst i
    rw [dite_eq_left (Nat.lt_succ_self _),Nat.sub_self]
    rfl
  have l : n+1 ≤ i := by omega
  rw [dite_eq_right (Nat.not_lt_of_ge l),show i - n = i - (n+1) + 1 by omega]
  rfl

end IU13B2.Dyadic.InternalTree.Loom
