import Directed.NeighborMove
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
open Wave
variable {A₁ A₂ B₁ B₂ : Weight c} {U₁ V₁ W₁ : Wave c}
open Product.Letter
variable {T₁ T₂ : Mirror M} {r r₁ r₂ : N M}

def firstFlip (i : N M) : Mirror M where
  run := flip i
  read := flipD i
  twice := flip_flip i
  near x y _ h j l := by rw [flip_bit,flip_bit,h j l]

theorem band_inner (A : Weight c) (i : N M) :
    Wave.cross (band A i) (band A i) = (band A i).sq + Wave.cross (band A i) (band A i).swap := by
  rw [←sq_eq,←plus_eq,comm]
  rfl

theorem reflected_band (A : Weight c) (i : N M) :
    Wave.cross (band A i) (band (pullW (firstFlip i) A) i) + (band A i).sq =
      Wave.cross (band A i) (band (pullW (firstFlip i) A) i).swap := by
  have h := mode_dot (band_mode A i) (pullW (firstFlip i) A)
  rw [inner_move,inner_move] at h
  have a := mode_dot (band_mode A i) A
  rw [band_inner] at a
  let U := band A i
  let T := firstFlip i
  have e : inner U.pos A + inner (pullW T U.pos) A =
      inner U.neg A + inner (pullW T U.neg) A := by
    rw [←inner_add,←inner_add]
    exact congrArg (fun f => dot c f A.val) (funext (band_mode A i).2.2)
  have t := congrArg (fun z => m*z) e
  dsimp only [U,T] at t
  grind only

theorem root_charge (A : Weight c) (i : N M) : (band A i).sq ≤ charge (firstFlip i) A i := by
  have h := reflected_band A i
  have t := sq_sub (band A i) (band (pullW (firstFlip i) A) i)
  unfold charge loss
  apply slack ((band (pullW (firstFlip i) A) i).sq + 2*(band A i).sq)
  grind only

theorem root_bound (A : Weight c) (i : N M) :
    (band A i).sq ≤ diff (A.proj i) ((pullW (firstFlip i) A).proj i) :=
  ll (root_charge _ _) (ll (leP _ _) (Or.inl (loss_drop _ _ _)))

end PrefixGap

end Directed
