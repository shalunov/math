import Directed.DensityGrowth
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
local instance : Std.Associative (times (M:=M)) := ⟨fun a b c => (Grid.chain a b c).symm⟩
local instance : Std.Commutative (times (M:=M)) := ⟨times_comm⟩
local infixl:70 " ⋆ " => times

variable {r u v y₀ : N M}

def sqr (n : N M) := n ⋆ n

theorem remove_factor (s : 0 < n) (a : l ⋆ n ≤ m ⋆ n) : l ≤ m :=
  (total _ _).resolve_right (fun t => nlt a (Product.product_strict t s))

theorem nonzero_factor (s : 0 < m) (t : 0 < n) : 0 < m ⋆ n := by
  have e := Product.product_strict s t
  rwa [times0] at e

theorem sqrD (a : Num A p) : Num A (fun x => sqr (p x)) := timesD a a

theorem nonzero_square (t : 0 < n) : 0 < sqr n := nonzero_factor t t

/-- Parent and child estimates use the same extra digit factor on
both branches. Thus the estimate adds exactly at every fork. -/
theorem variance_fork {P Q a b c d : N M}
    (p : 0 < plus a b)
    (x : c ⋆ P ⋆ ev (plus (sqr a) (sqr b)) ≤ sqr a ⋆ Q ⋆ ev (sqr (plus a b)))
    (y : d ⋆ P ⋆ ev (plus (sqr a) (sqr b)) ≤ sqr b ⋆ Q ⋆ ev (sqr (plus a b))) :
    (plus c d) ⋆ P ≤ sqr (plus a b) ⋆ Q := by
  have z := sum_mono x y
  rw [←add_times,←add_times,←add_times,←add_times] at z
  have h : 0 < plus (sqr a) (sqr b) := by
    rcases total a 0 with r|r
    · have e : a = 0 := r.resolve_right (lt0 a)
      rw [e,zp] at p
      exact tll (nonzero_square p) (leQ _ _)
    exact tll (nonzero_square r) (leP _ _)
  apply remove_factor (tll h (leP _ _))
  apply ll z
  apply Or.inl
  unfold ev
  rw [times_add,times_add]
  congr 1 <;> ac_rfl

end Predictor

end Directed
