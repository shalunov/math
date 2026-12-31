import Directed.RatioChange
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


namespace Predictor
open RR.Internal.Consumer RR.Internal.Reading Labels MaskRead
variable {D : Real M → Prop} {F : Real M → Real M}
variable {b₀ : N M}
set_option maxHeartbeats 1400000
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid
open FirstJump.Transfer.Internal (plus_eq)
variable {a₁ a₂ b₁ b₂ x₁ x₂ α β γ δ ε ρ ξ θ ζ η ω χ ν μ κ : N M}
set_option maxHeartbeats 2500000
set_option maxRecDepth 4800

theorem diff_bounds (a b : N M) : a ≤ b + diff a b ∧ b ≤ a + diff a b := by
  have x := zle (diff a b)
  rcases diff_spec a b with v|v <;> grind only

theorem diff_through (a b c d e f : N M) :
    diff (a*f) (e*b)*d ≤ diff (a*d) (c*b)*f + diff (c*f) (e*d)*b := by
  obtain ⟨x,y⟩ := diff_bounds (a*d) (c*b)
  obtain ⟨z,w⟩ := diff_bounds (c*f) (e*d)
  rcases diff_spec (a*f) (e*b) with h|h
  · have s := sum_mono (mul_rle x f) (mul_rle z b)
    simp only [plus_eq] at s
    apply pad _ _ _ s
    grind
  have s := sum_mono (mul_rle y f) (mul_rle w b)
  simp only [plus_eq] at s
  apply pad _ _ _ s
  grind

theorem sqr_via (h : α ≤ β+γ) : α*α ≤ 2*(β*β+γ*γ) := by
  apply ll (products h h)
  apply pad _ _ _ (young β γ)
  grind

theorem charge_upper (p : 0 < a₂) (q : 0 < b₂) (z : N M) :
    (diff (a₁*b₂) (b₁*a₂)*z)*(diff (a₁*b₂) (b₁*a₂)*z)*ω ≤
      (chargeAt a₁ a₂ b₁ b₂ ω+1)*((a₂*b₂*z)*(a₂*b₂*z)) := by
  have u := le_of_lt (charge_spec a₁ a₂ b₁ b₂ ω p q).2
  apply ll _ (ll (mul_rle u (z*z)) _)
  · exact Or.inl (by grind)
  exact Or.inl (by grind)

theorem charge_triangle (a b c d e f ω : N M) (p : 0 < b) (q : 0 < d) (r : 0 < f) :
    chargeAt a b e f ω ≤ 2*(chargeAt a b c d ω + chargeAt c d e f ω + 2) := by
  have s := mul_pos (mul_pos p r) q
  have t := mul_rle (charge_spec a b e f ω p r).1 (d*d)
  have z := mul_rle (sqr_via (diff_through a b c d e f)) ω
  have y := mul_lle 2 (sum_mono (charge_upper (a₁:=a) (b₁:=c) (ω:=ω) p q f)
    (charge_upper (a₁:=c) (b₁:=e) (ω:=ω) q r b))
  simp only [plus_eq] at y
  apply dropR (mul_pos s s)
  apply ll _ (ll t (ll _ (ll z (ll _ (ll y _))))) <;> exact Or.inl (by grind)

end Predictor

end Directed
