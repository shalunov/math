import Directed.ExpensePath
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
variable {r u v y₀ L : N M}
variable {p₁ p₂ p₃ p₄ : Γ → N M}
local instance : Std.Associative (times (M:=M)) := ⟨fun a b c => (Grid.chain a b c).symm⟩
local instance : Std.Commutative (times (M:=M)) := ⟨times_comm⟩
local infixl:70 " ⋆ " => times

def Weight (a b c p q m e l : N M) :=
  a ⋆ (stretch c l ⋆ p) ≤ sqr b ⋆ stretch (stretch q e) m

theorem weight_zero (b c p q m e l : N M) : Weight 0 b c p q m e l := by
  unfold Weight
  rw [times0];exact zle _

theorem weight_end {a b c p q : N M} (t : a ≤ b) (s : p ≤ stretch q e)
    (u : stretch c l ≤ stretch b m) : Weight a b c p q m e l := by
  apply ll (Grid.scaled_mono t _)
  apply ll (Energy.left_mono b (Grid.scaled_mono u _))
  apply ll (Energy.left_mono b (Energy.left_mono _ s))
  apply Or.inl
  unfold sqr
  rw [←power_left m,←power_left m]
  ac_rfl

theorem weight_part {a b c p q t s : N M}
    (h : Weight a b c (p ⋆ ev t) (q ⋆ sqr s) (S m) e l) :
    a ⋆ (stretch c l ⋆ p) ⋆ ev t ≤ sqr b ⋆ stretch (stretch q e) m ⋆ ev (sqr s) := by
  unfold Weight at h
  rw [stretch_s,←times_shift,←times_shift,←times_add] at h
  rw [Grid.chain (stretch c l),Grid.chain a _ (ev t),Grid.chain (sqr b)] at h
  exact h

theorem weight_fork {a b c p q v w : N M}
    (t : 0 < plus v w)
    (x : Weight a v c (p ⋆ ev (plus (sqr v) (sqr w))) (q ⋆ sqr (plus v w)) (S m) e l)
    (y : Weight b w c (p ⋆ ev (plus (sqr v) (sqr w))) (q ⋆ sqr (plus v w)) (S m) e l) :
    Weight (plus a b) (plus v w) c p q m e l :=
  variance_fork t (weight_part x) (weight_part y)

theorem weight_root {a b : N M} (t : a ≤ b) (s : Weight a b b 1 1 0 e l) :
    stretch a l ≤ stretch b e := by
  rcases total b 0 with h|h
  · have q := ll t h
    rw [q.resolve_right (lt0 _),zero_stretch]
    exact zle _
  apply remove_factor h
  unfold Weight at s
  rw [times_one,stretch_zero] at s
  rw [← power_left,←power_left] at s
  rw [← power_left,← power_left]
  unfold sqr at s
  rw [times_one] at s
  apply ll _ (ll s _)
  · exact Or.inl (by ac_rfl)
  exact Or.inl (by ac_rfl)

end Predictor

end Directed
