import RR.ModelOneTail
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

variable {b d B C : N M}
def overflow (H : Real M → N M) (B C n : N M) (x : Real M) :=
  times (S C) B ≤ times (pow n) (H x)

theorem overflowR (u : Measured H) (B C n : N M) :
    Region M (overflow H B C n) :=
  fun x => (Num.const _).le (timesD (Num.const _) (u x))

theorem overflowL (l : Window k H) (B C n : N M) :
    Local k (overflow H B C n) := by
  intro x y h
  unfold overflow
  rw [l x y h]
  exact id

theorem overflow_price (c : Coins m) (p : Measured H) (t : Window c.width H)
    (g : times (pow n) (mass c H) ≤ times C (times m B)) :
    times (times (times m B) (times m B)) (size (overflow H B C n) c.width) ≤
    stretch (variance c H) (ev n) := by
  let X := scale (pow n) (scale m H)
  let Y := scale (pow n) (constant (mass c H))
  have u : Measured X := scaleM _ (scaleM _ p)
  have v : Measured Y := scaleM _ (constM _)
  have l : Window c.width X := fun x y h =>
    congrArg (times _) (congrArg (times _) (t x y h))
  have e : Window c.width Y := fun _ _ _ => rfl
  have j := gap_norm c u v l e (times m B)
  unfold X Y at j
  rw [norm_scale c _ (scaleM m p) (constM _),pow_mul,power_left] at j
  refine ll (left_mono _ ?_) j
  apply size_mono (overflowR p _ _ _) (aboveR u v _) _
  intro x h
  apply ll (sum_mono g (refl _))
  rw [←timesS]
  exact ll (Or.inl (by ac_rfl)) (ll (left_mono m h) (Or.inl (by unfold X scale;ac_rfl)))

theorem vol_square (d n : N M) :
    pow (times n (ev d)) ≤
      times (volume (eight (pow d)) n) (volume (eight (pow d)) n) := by
  rw [eight_pow,volume_pow,pow_mul,ev,times_add]
  have t : d ≤ S (S (S d)) := ll (.inr (next _)) (ll (.inr (next _)) (.inr (next _)))
  exact Radius.pow_mono (sum_mono (left_mono _ t) (left_mono _ t))

end Energy

end Shift
end Lottery
end Listing
end RR.Internal
