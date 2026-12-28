import RelayLensSyntax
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


def holdInputs : Nat → Formula
  | 0 => .mem 1 0
  | n+1 => both (.mem (n+2) 0) (holdInputs n)

theorem holdInputs.on (V : ZFCModel.{0}) (s : Nat → V.obj) (H : V.obj) (n : Nat)
    (t : ∀ j, V.mem (s j) H) :
    (holdInputs n).holds V.mem (push H s) := by
  induction n with
  | zero => exact t 0
  | succ n ih => exact (holds_both V.toSets _ _ _).mpr ⟨t _,ih⟩

theorem holdInputs.off (V : ZFCModel.{0}) (s : Nat → V.obj) (Y H : V.obj) (n : Nat)
    (t : Sat V Y (push H s) (holdInputs n)) :
    ∀ j, j ≤ n → V.mem (s j) H := by
  induction n with
  | zero =>
    intro j a
    obtain rfl := Nat.eq_zero_of_le_zero a
    exact t
  | succ n ih =>
    obtain ⟨k,l⟩ := (inside_both _ _ _ _ _).mp t
    intro j a
    rcases Nat.eq_or_lt_of_le a with rfl|z
    · exact k
    exact ih l _ (Nat.le_of_lt_succ z)

def benchPick (i : Nat) := if i ≤ 10 then i else 2

noncomputable def benchStatement : Formula :=
  ex (both (holdInputs 10) (both
    (.all (.imp (.mem 0 1) (subset 0 1)))
    (both (.all (.imp (.mem 0 1) (.all (.imp (subset 0 1) (.mem 0 2)))))
      (both (scopeBy 0 (push 2 (fun _ => 3)) (combineLaws (strongLaws (jointRequests.map coreCut))))
        (scopeBy 0 (fun i => benchPick i + 1) (ciReadBench 1 2 4 5 6 7 8 9 0 10).choose)))))

end IU13B2.Dyadic.InternalTree.Loom
