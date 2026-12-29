import RR.ModelIndicator
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

namespace Listing
open Computes IU8114.Finite
variable {a b c d f : Fn M}

variable {P Q : N M → Real M → Prop}

namespace Lottery
namespace Shift

namespace Energy
variable {F H : Real M → N M} {c : Coins m} {Y : Γ → Real M} {r : Rays M}

local instance : Std.Associative (@plus M) := ⟨add_assoc⟩
local instance : Std.Commutative (@plus M) := ⟨comm⟩
local instance : Std.Associative (@times M) := ⟨fun a b c => (Grid.chain a b c).symm⟩
local instance : Std.Commutative (@times M) := ⟨times_comm⟩
variable {U W₁ : Real M → N M}

def fourthPower (M : Model.{u}) := S (eighth M)
def fifthPower (M : Model.{u}) := S (fourthPower M)
def separation (a : N M) := ev (plus a (fifthPower M))

theorem eight_times (n : N M) : eight n = times (pow (eighth M)) n := by
  rw [power_left]
  change eight n = stretch n (S (S (S 0)))
  simp only [eight,stretch_s,stretch_zero,ev]

theorem pow_next (d : N M) : pow (S d) = plus (pow d) (pow d) := stretch_s _ _
theorem pow_mul (x y : N M) : times (pow x) (pow y) = pow (plus x y) := by
  rw [power_right,pow,←stretch_assoc]
  rfl
theorem strip_power {x y : N M} (d : N M) (h : times (pow d) x ≤ times (pow d) y) :
    x ≤ y := by
  rw [power_left,power_left] at h
  exact cancel_stretch h

theorem coefficient {a d : N M} (h : separation a ≤ d) :
    plus (times (pow (plus a (fifthPower M))) (pow (plus a (fifthPower M))))
      (eight (pow d)) ≤ times (pow (fourthPower M)) (pow d) := by
  rw [pow_mul,eight_times,fourthPower,pow_next,add_times]
  apply sum_mono _ (refl _)
  rw [pow_mul]
  exact Radius.pow_mono (ll h (leQ _ _))

theorem mixing_term {P D C m l : N M} (h : times (pow (fourthPower M)) P ≤ m) :
    times (plus l l) (times (eight D) (times P C)) ≤ times l (times m (times D C)) := by
  rw [eight_times]
  have v := left_mono l (Grid.scaled_mono h (times D C))
  unfold fourthPower at v
  rw [pow_next,add_times] at v
  rw [add_times]
  apply ll _ v
  rw [add_times,times_add]
  exact Or.inl (by ac_rfl)

theorem remainder {P C m a d : N M} (v : P ≤ m) (y : C ≤ m) (h : separation a ≤ d) :
    times (plus (times (pow (plus a (fifthPower M))) (pow (plus a (fifthPower M))))
      (eight (pow d))) (times m (plus P C)) ≤
    times (pow (fifthPower M)) (times (pow d) (times m m)) := by
  apply ll (Grid.scaled_mono (coefficient h) _)
  apply ll (left_mono _ (left_mono _ (sum_mono v y)))
  rw [fifthPower,pow_next,add_times,times_add,times_add]
  exact Or.inl (by ac_rfl)

theorem dyadic_bound {P C m a d : N M} (v : P ≤ pow m) (y : C ≤ pow m)
    (h : separation a ≤ d) (u : times (pow (fourthPower M)) P ≤ pow m)
    (g : let l := pow (plus a (fifthPower M))
         times (plus l l) (times (pow m) (times (pow d) C)) ≤
         plus (times (plus l l) (times (eight (pow d)) (times P C)))
           (times (plus (times l l) (eight (pow d))) (times (pow m) (plus P C)))) :
    stretch C a ≤ pow m := by
  let l := pow (plus a (fifthPower M))
  have w := ll g (sum_mono (mixing_term (l:=l) u) (remainder v y h))
  rw [add_times] at w
  have b := strip w
  rw [←power_left]
  apply strip_power (fifthPower M)
  apply strip_power d
  apply strip_power m
  unfold l at b
  rw [←pow_mul] at b
  exact ll (Or.inl (by ac_rfl)) (ll b (Or.inl (by ac_rfl)))

end Energy

end Shift
end Lottery
end Listing
end RR.Internal
