import Directed.TwistTable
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

variable {E U₀ V₀ : Real M → Prop}

theorem union_bound (a : Region M D₀) (b : Region M E) (c : Region M U₀) (d : Region M V₀)
    (s : Local n D₀) (t : Local n E) (f : ∀ x, D₀ x → U₀ x)
    (g : ∀ x, E x → U₀ x) (u : ∀ x, D₀ x → E x → V₀ x) :
    size D₀ n + size E n ≤ size U₀ n + size V₀ n := by
  let P := fun x => E x ∧ ¬D₀ x
  let Q := fun x => E x ∧ D₀ x
  have p : Region M P := fun x => (b x).and (a x).neg
  have q : Region M Q := fun x => (b x).and (a x)
  have z : Region M (fun x => D₀ x ∨ P x) := fun x => (a x).or (p x)
  have v : size D₀ n + size P n ≤ size U₀ n := by
    rw [←plus_eq,←size_add (T:=fun x => D₀ x ∨ P x) a p s (fun _ r w => w.2 r) (fun _ => Iff.rfl)]
    exact size_mono z c _ (fun x h => h.elim (f x) fun y => g x y.1)
  have w : size E n = size Q n + size P n := by
    apply size_add q p (meetL t s) (fun _ r w => w.2 r.2)
    intro x
    exact ⟨fun y => (em (D₀ x)).imp (fun e => ⟨y,e⟩) (fun e => ⟨y,e⟩),
      fun h => h.elim And.left And.left⟩
  rw [w]
  rw [show size D₀ n + (size Q n + size P n) = size D₀ n + size P n + size Q n from
    (show ∀ a b c : N M, a + (b + c) = a + c + b by intro a b c;grind only) _ _ _]
  exact add_bound v (size_mono q d _ fun x h => u x h.2 h.1)

theorem gate_prefix (u : Agree X Y n) : gate r X n ↔ gate r Y n := by
  by_cases a : trig 1 r n
  · have t := sub_eq a.1
    rw [←succ_add] at t
    have z : IU823FO.cut n 1 < n := Sle.mp (.inl t)
    rw [gate,gate,u _ z]
  simp [gate,a]

theorem same_child (s : safe r n) (a : ¬gate r X n) :
    Agree X Y (S n) ↔ Agree (twist r X) (twist r Y) (S n) := by
  have z (q : Agree X Y n) : bit (twist r X) n = bit (twist r Y) n ↔ bit X n = bit Y n := by
    rw [unchanged a,unchanged (mt (gate_prefix q).mpr a)]
  constructor
  · intro h j l
    have x := h.mono (le_of_lt (next n))
    rcases ltS.mp l with rfl|t
    · exact (z x).mpr (h _ (next _))
    exact twist_safe s x _ t
  intro h j l
  have x := (safe_both s).mpr (h.mono (le_of_lt (next n)))
  rcases ltS.mp l with rfl|t
  · exact (z x).mp (h _ (next _))
  exact x _ t

theorem cross_child (a : gate r X n) (u : Agree X Y (S n))
    (v : Agree (twist r X) (twist r Y) (S n)) : Agree X Y (S (S n)) := by
  have z := (gate_prefix (u.mono (le_of_lt (next n)))).mp a
  have t := v _ (next n)
  rw [twist_bit,twist_bit,keyBit,keyBit,ite_eq_left a,ite_eq_left z,u n (next _)] at t
  intro i l
  rcases ltS.mp l with rfl|e
  · rcases bit_cases Y n with y|y <;> rcases bit_cases X (S n) with p|p <;>
      rcases bit_cases Y (S n) with q|q <;> simp [y,p,q,IU823FO.bx,Energy.unit_ne,Ne.symm Energy.unit_ne] at t ⊢
  exact u _ e

end Binary

end Directed
