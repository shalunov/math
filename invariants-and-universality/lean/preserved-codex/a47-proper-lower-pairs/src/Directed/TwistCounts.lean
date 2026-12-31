import Directed.TwistBranch
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000

namespace Binary
open Predictor Tensor RR.Internal.Reading
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid
open FirstJump.Transfer.Internal (plus_eq)
variable {a₁ a₂ b₁ b₂ x₁ x₂ α β γ δ ε ρ ξ θ ζ η ω χ ν μ κ : N M}
set_option maxHeartbeats 2500000
set_option maxRecDepth 4800
variable {r s₁ s₂ h₁ h₂ l₁ l₂ z₁ z₂ W₁ c₁ c₂ : N M}
variable {P₁ P₂ : Track M} {D₀ : Real M → Prop} {Φ : Real M → Real M}
variable {τ : N M → Real M → N M} {S₀ : N M → Real M → Real M}
open PrefixGap
variable {g : Fn M}

theorem twist_parent (a : Region M D₀) (s : Local m D₀) (l : n ≤ m) (u : safe r n)
    (X : Real M) :
    amt (fun x => D₀ (twist r x)) X n (S m) = 2 * amt D₀ (twist r X) n m := by
  have e : onBlock (fun x => D₀ (twist r x)) X n =
      fun x => onBlock D₀ (twist r X) n (twist r x) := by
    funext x
    exact propext (and_congr_left' (safe_both u))
  unfold amt
  rw [e,twist_size (blockR a _ _) (blockL s _ l)]

theorem twist_branch (a : Region M D₀) (s : Local m D₀) (l : S n ≤ m) (u : safe r n)
    (X : Real M) :
    let b := fun k => amt (fun x => D₀ (twist r x)) X k (S m)
    let c := 2 * amt D₀ (twist r X) (S n) m
    (¬gate r X n → b (S n) = c) ∧ (gate r X n → b (S n)+c ≤ b n + b (S (S n))) := by
  let G := fun x => D₀ (twist r x)
  let E := fun x => onBlock D₀ (twist r X) (S n) (twist r x)
  have g : Region M G := fun x => a (twistD r x)
  have y : Local (S m) G := fun _ _ w => s _ _ (twist_next _ w)
  have d : Region M E := fun x => blockR a _ _ (twistD r x)
  have o : Local (S m) E := fun _ _ q => blockL s _ l _ _ (twist_next _ q)
  have z : size E (S m) = 2 * amt D₀ (twist r X) (S n) m :=
    twist_size (blockR a _ _) (blockL s _ l) r
  dsimp only
  rw [←z]
  constructor
  · intro t
    have e : onBlock G X (S n) = E := by
      funext x
      exact propext (and_congr_left' (same_child u t))
    exact congrArg (fun d => size d (S m)) e
  intro t
  exact union_bound (blockR g _ _) d (blockR g _ _) (blockR g _ _)
    (blockL y _ (ll l (le_of_lt (next m)))) o
    (fun _ v => ⟨v.1.mono (le_of_lt (next _)),v.2⟩)
    (fun _ v => ⟨(safe_both u).mpr (v.1.mono (le_of_lt (next _))),v.2⟩)
    (fun _ v w => ⟨cross_child t v.1 w.1,v.2⟩)

end Binary

end Directed
