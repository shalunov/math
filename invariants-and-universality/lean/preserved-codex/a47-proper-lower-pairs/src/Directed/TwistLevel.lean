import Directed.Twist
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

def safe (r n : N M) := ∀ j, S j = n → PrefixGap.residue j ≠ r

theorem gate_eq (u : Agree X Y n) (l : j < n) (r : N M) :
    gate r X j ↔ gate r Y j := by
  by_cases a : trig 1 r j
  · have b := sub_eq a.1
    have t : IU823FO.cut j 1 ≤ j := ll (leQ _ _) (.inl b)
    rw [gate,gate,u _ (llt t l)]
  simp [gate,a]

theorem twist_next (r : N M) (u : Agree X Y (S n)) : Agree (twist r X) (twist r Y) n := by
  intro j z
  have l := IU823FO.trans z (next n)
  rw [twist_bit,twist_bit,u j l,keyBit,keyBit,u _ (ltS.mpr (Sle.mpr z)),gate_eq u l]

theorem twist_safe (u : safe r n) (h : Agree X Y n) : Agree (twist r X) (twist r Y) n := by
  intro j z
  rw [twist_bit,twist_bit,h j z,keyBit,keyBit,gate_eq h z]
  split
  · rename_i a
    exact congrArg _ (h (S j) ((Sle.mpr z).resolve_left fun e => u _ e a.1.2))
  rfl

theorem safe_both (u : safe r n) : Agree X Y n ↔ Agree (twist r X) (twist r Y) n := by
  apply Iff.intro (twist_safe u)
  intro t
  simpa only [twist_twice] using twist_safe u t

theorem double_safe (r n : N M) : safe r n ∨ safe r (S n) := by
  apply or_iff_not_imp_left.mpr
  intro w j h
  obtain ⟨i,e⟩ := not_forall.mp w
  obtain ⟨q,c⟩ := not_imp.mp e
  have a := not_not.mp c
  have b := consecutive i
  rw [q,a] at b
  exact (show j = n from injS h).symm ▸ b

theorem safe_parent (a : PrefixGap.residue n = r) : safe r n := by
  rintro i rfl
  exact fun h => consecutive i (a.trans h.symm)

end Binary

end Directed
