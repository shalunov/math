import Directed.ChargeLimit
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

def saved (x y W z : N M) :=
  ∃ q r, r ≤ W ∧ z = q*W+r ∧ x*W ≤ y*pow q*(W+r)

theorem saved_zero (W : N M) : saved 1 1 W 0 := by
  refine ⟨0,0,zle _,by grind only,?_⟩
  rw [show pow (0:N M) = 1 from stretch_zero 1]
  exact .inl (by grind only)

theorem roll (a : 0 < ω) (z : N M) :
    ∃ d r, r ≤ ω ∧ z = d*ω+r ∧ ω+z ≤ pow d*(ω+r) := by
  obtain ⟨u,v⟩ := units_spec z a
  obtain ⟨r,t⟩ := apart u
  let d := units z ω
  rw [plus_eq] at t
  have h : r ≤ ω := by
    apply (total _ _).resolve_right
    intro w
    apply nlt _ v
    exact ll (add_bound (refl _) (le_of_lt w)) (.inl t.symm)
  refine ⟨d,r,h,t,?_⟩
  have c := Sle.mpr (Cubical.depth_large d)
  rw [PrefixGap.succ_add] at c
  rw [t]
  apply pad _ _ _ (add_bound (mul_rle c (ω+r)) (zle (d*r)))
  unfold d
  grind only

theorem saved_push (a : 0 < ω) (h : saved x₁ x₂ ω α)
    (b : a₁*ω ≤ a₂*(ω+β)) :
    saved (x₁*a₁) (x₂*a₂) ω (α+2*β) := by
  obtain ⟨q,r,t,e,u⟩ := h
  obtain ⟨d,v,l,s,w⟩ := roll a (r+2*β)
  refine ⟨plus q d,v,l,?_,?_⟩
  · rw [e,plus_eq]
    grind only
  have z : pow (plus q d) = pow q*pow d := by
    rw [←mul_eq,power_right,pow,stretch_assoc];rfl
  have g := products u b
  have y : (ω+r)*(ω+β) ≤ ω*(ω+(r+2*β)) := by
    apply pad _ _ _ (mul_rle t β)
    grind only
  have o := mul_lle (x₂*pow q*a₂) (ll y (mul_lle ω w))
  rw [z]
  apply dropR a
  apply pad _ _ _ (add_bound g o)
  grind only

theorem saved_end (a : 0 < ω) (h : saved x₁ x₂ ω α) (b : α ≤ β*ω) :
    x₁ ≤ stretch x₂ (S β) := by
  obtain ⟨q,r,t,e,u⟩ := h
  have l : q ≤ β := dropR a (ll (leP _ _) (ll (.inl e.symm) b))
  apply ll _ (stretch_later (monoS l) _)
  rw [←power_right,mul_eq,double_power]
  apply dropR a
  apply pad _ _ _ (add_bound u (mul_lle (x₂*pow q) t))
  grind only

end Binary

end Directed
