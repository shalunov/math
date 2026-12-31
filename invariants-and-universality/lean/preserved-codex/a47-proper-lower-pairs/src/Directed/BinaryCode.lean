import Directed.TrimTable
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

def hard (P : Track M) (n : N M) :=
  ∃ l, ∀ j, l ≤ j → 3 * P.den j n ≤ 4 * P.num j n

def divisor (P : Track M) (n : N M) := if hard P n then (1:N M) else 2

theorem hardD (P : Track M) (v : Num A p) : IU823FO.D A (fun z => hard P (p z)) := by
  apply IU823FO.D.exN
  apply IU823FO.D.allN
  let l := (Num.norm (V.last A)).up
  let j := Num.norm (V.last A.up)
  exact (l.le j).imp ((timesD (Num.const _) (P.denD j v.up.up)).le
    (timesD (Num.const _) (P.numD j v.up.up)))

theorem divisorD (P : Track M) (v : Num A p) : Num A (fun z => divisor P (p z)) :=
  Num.cond (hardD P v) (Num.const _) (Num.const _)

def code (P : Track M) : Track M where
  num := fun _ _ => 1
  den := fun _ n => divisor P n
  numD := fun _ _ => Num.const _
  denD := fun _ h => divisorD P h

theorem code_proper (P : Track M) : Proper (code P) := by
  intro j n
  change 0 < divisor P n ∧ 1 ≤ divisor P n
  unfold divisor
  split
  · exact ⟨one_pos,refl _⟩
  exact ⟨PrefixGap.two_pos _,le_of_lt (next _)⟩

theorem proper_active (u : Proper P₁) : ActiveTail P₁ :=
  fun _ => ⟨0,fun j _ i _ => (u j i).1⟩

theorem code_smooth (P : Track M) : Together (code P) (code P) := by
  intro i t
  refine ⟨0,fun j l _ _ => ?_⟩
  change t*diff (1*divisor P i) (1*divisor P i) ≤ divisor P i*divisor P i
  rw [show diff (1*divisor P i) (1*divisor P i) = 0 from diff_unique (.inl (by grind only)),
    show t*0 = 0 by grind only]
  exact zle _

theorem soft_late (a : Proper P₁) (s : Together P₁ P₁) (v : ¬hard P₁ n) :
    ∃ l, ∀ j, l ≤ j → 8 * P₁.num j n ≤ 7 * P₁.den j n := by
  obtain ⟨l,r⟩ := s n 8
  have g := not_forall.mp (show ¬∀ j, l ≤ j → 3 * P₁.den j n ≤ 4 * P₁.num j n from
    fun w => v ⟨l,w⟩)
  obtain ⟨i,z⟩ := g
  obtain ⟨u,w⟩ := not_imp.mp z
  have b := le_of_lt ((total _ _).resolve_left w)
  refine ⟨l,fun j t => ?_⟩
  apply dropR (a i n).1
  have q := r j i t u
  unfold closeCounts at q
  have c := mul_lle 8 (diff_bounds (P₁.num j n*P₁.den i n) (P₁.num i n*P₁.den j n)).1
  apply pad _ _ _ (add_bound c (add_bound q (mul_rle b (2*P₁.den j n))))
  grind only

end Binary

end Directed
