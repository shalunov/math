import Directed.CubeWeight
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

namespace PrefixGap
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid
open FirstJump.Transfer.Internal (plus_eq)
open Energy
variable {F G H₀ L U₀ V₀ : Real M → N M} {C₀ : Coins m} {φ ψ : Real M → Real M}
set_option maxHeartbeats 2400000
set_option maxRecDepth 4400
variable {c : Coins m}
open Weight

structure Wave (c : Coins m) where
  pos : Weight c
  neg : Weight c

namespace Wave
def plusW (X Y : Wave c) : Wave c := ⟨X.pos.add Y.pos,X.neg.add Y.neg⟩
def swap (X : Wave c) : Wave c := ⟨X.neg,X.pos⟩
def amplify (q : N M) (X : Wave c) : Wave c := ⟨X.pos.scalar q,X.neg.scalar q⟩
def sq (X : Wave c) := norm c X.pos.val X.neg.val
def cross (X Y : Wave c) := inner X.pos Y.pos + inner X.neg Y.neg

theorem sq_eq (X : Wave c) : cross X X.swap + X.sq = cross X X :=
  norm_eq c X.pos.read X.neg.read

theorem cross_sym (X Y : Wave c) : cross X Y = cross Y X := by
  unfold cross
  rw [Weight.sym X.pos,Weight.sym X.neg]

theorem cross_swap (X Y : Wave c) : cross X.swap Y = cross X Y.swap := by
  unfold swap cross
  exact comm _ _

theorem cross_add (X Y Z : Wave c) :
    cross (X.plusW Y) Z = cross X Z + cross Y Z := by
  simp only [plusW,cross,inner_add]
  grind only

theorem add_cross (X Y Z : Wave c) :
    cross X (Y.plusW Z) = cross X Y + cross X Z := by
  rw [cross_sym,cross_add,cross_sym Y,cross_sym Z]

theorem cross_scale (X Y : Wave c) (q : N M) :
    cross (X.amplify q) Y = q*cross X Y := by
  simp only [amplify,cross,inner_scale]
  grind only

theorem scale_cross (X Y : Wave c) (q : N M) :
    cross X (Y.amplify q) = q*cross X Y := by
  rw [cross_sym,cross_scale,cross_sym Y]

theorem sq_scale (X : Wave c) (q : N M) : (X.amplify q).sq = q*q*X.sq :=
  norm_scale c q X.pos.read X.neg.read

theorem sq_sum (X Y : Wave c) :
    (X.plusW Y).sq + 2*cross X Y.swap = X.sq+Y.sq+2*cross X Y := by
  have t := (X.plusW Y).sq_eq
  change cross (X.plusW Y) (X.swap.plusW Y.swap) + _ = _ at t
  rw [cross_add,add_cross,add_cross,cross_add,add_cross,add_cross,
    cross_sym Y X.swap,cross_swap,cross_sym Y X] at t
  have := X.sq_eq
  have := Y.sq_eq
  grind only

theorem sq_sub (X Y : Wave c) :
    (X.plusW Y.swap).sq + 2*cross X Y = X.sq+Y.sq+2*cross X Y.swap := by
  have h : Y.swap.sq = Y.sq := by
    have t := Y.swap.sq_eq
    rw [cross_swap,cross_swap] at t
    have := Y.sq_eq
    change cross Y Y.swap + Y.swap.sq = cross Y Y at t
    grind only
  rw [←h]
  exact sq_sum X Y.swap

theorem young_bound (X Y : Wave c) (q r : N M) :
    2*(q*(r*cross X Y)) ≤ q*q*X.sq+r*r*Y.sq+2*(q*(r*cross X Y.swap)) := by
  have h := sq_sub (X.amplify q) (Y.amplify r)
  rw [cross_scale,scale_cross,sq_scale,sq_scale,cross_scale] at h
  change _ = _ + 2*(q*cross X (Y.swap.amplify r)) at h
  rw [scale_cross] at h
  rw [←h]
  exact ll (leP _ _) (Or.inl (comm _ _))

end Wave
end PrefixGap

end Directed
