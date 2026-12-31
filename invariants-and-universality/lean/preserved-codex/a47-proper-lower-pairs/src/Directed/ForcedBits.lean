import Directed.TwistForecast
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

open Energy
variable {L H₀ : N M → Prop} {E : Real M → Prop}

theorem charge_halves (a : Region M D₀) (b : Region M E) (u : Local i D₀) (v : Local (S i) E)
    (w : ∀ x, E x → D₀ x) (t : ∀ x, E x → E (flip i x) → False)
    (h : Thin D₀ n) : Thin E (S n) := by
  let Q := fun x => E (flip i x)
  have d : Region M Q := fun x => b (flipD i x)
  have g : Region M (fun x => E x ∨ Q x) := fun x => (b x).or (d x)
  have y : size Q (S i) = size E (S i) :=
    (mirror_action (firstFlip i)).count E b _ v
  have o : plus (size E (S i)) (size Q (S i)) ≤ size D₀ (S i) := by
    rw [←size_add (T:=fun x => E x ∨ Q x) b d v t (fun _ => Iff.rfl)]
    apply size_mono g a _
    exact fun x r => r.elim (w x) (fun z => u _ _ (flip_near _ _) (w _ z))
  rw [y] at o
  apply Reading.clopen_thin b v
  have z := clopen_price a (u.upward (le_of_lt (next _))) h
  have r := stretch_mono n o
  rw [stretch_s]
  rw [←stretch_add]
  exact ll r z

def passes (L H : N M → Prop) (n : N M) (X : Real M) :=
  ∀ i, i < n → L i → (bit X i = 1 ↔ H i)

theorem passesD (a : LocalPred M L) (b : LocalPred M H₀) :
    ChoiceDef M (passes L H₀) := by
  intro Γ A _ _ n x
  apply IU823FO.D.allN
  let i := Num.norm (V.last A)
  exact (i.lt n.up).imp ((a i).imp (((bitD x.up i).eq (Num.const _)).iff (b i)))

theorem passesL (L H : N M → Prop) (n : N M) : Local n (passes L H n) := by
  intro X Y u v i l e
  rw [←u i l]
  exact v i l e

theorem passes_cut (a : LocalPred M L) (b : LocalPred M H₀) (v : L i) (l : m ≤ i)
    (h : Thin (passes L H₀ m) n) : Thin (passes L H₀ (S i)) (S n) := by
  have p (k) : Region M (passes L H₀ k) := fun x => passesD a b (Num.const _) x
  apply charge_halves (p m) (p (S i)) ((passesL _ _ m).upward l) (passesL _ _ _)
    (fun _ g j t => g _ (tll t (ll l (le_of_lt (next _))))) _ h
  intro x g y
  have t := (g i (next _) v).trans (y i (next _) v).symm
  rw [flip_bit] at t
  rcases bit_cases x i with e|e <;> simp [e,other,unit_ne,Ne.symm unit_ne] at t

end Binary

end Directed
