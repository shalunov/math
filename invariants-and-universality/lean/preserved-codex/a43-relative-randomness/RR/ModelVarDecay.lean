import RR.ModelMeanStep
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

variable {d : N M}

theorem var_decay (c : Coins m) (u : Measured F) (v : Window k F)
    (b : k ≤ c.width) (a : ∀ i, i < eight (pow d) → r.Reaches i k c.width)
    (l : ev (ninth M) ≤ d) :
    times (pow (fourthPower M)) (variance c (neighbor r (eight (pow d)) F)) ≤
    times (times (pow d) (pow d)) (variance c F) := by
  let D := pow d
  let x := variance c (neighbor r (eight D) F)
  let y := times (times D D) (variance c F)
  have w := var_step c u v b (neighborW u v a) a (pow (ninth M)) D
  have e : plus (pow (ninth M)) (pow (ninth M)) =
      times (pow (fifthPower M)) (pow (fifthPower M)) := by
    rw [pow_mul,←pow_next,ninth,show S (plus (fourthPower M) (fifthPower M)) =
      plus (fifthPower M) (fifthPower M) from by rw [comm,fifthPower,ps]]
  rw [e] at w
  have t : times (pow (fifthPower M)) x ≤ plus x y := by
    apply strip_power d
    apply strip_power (fourthPower M)
    have z := ll w (Grid.scaled_mono (ninth_coefficient l) (plus x y))
    refine ll ?_ (ll z (Or.inl ?_))
    · have j : pow (fourthPower M) ≤ pow (fifthPower M) :=
        Radius.pow_mono (Or.inr (next _))
      exact ll (Grid.scaled_mono j _) (Or.inl (by unfold x D; ac_rfl))
    ac_rfl
  rw [fifthPower,pow_next,add_times] at t
  apply strip (d:=x)
  exact ll (sum_mono (by rw [power_left]; exact Reading.stretch_ge _ _) (refl _)) t

end Energy

end Shift
end Lottery
end Listing
end RR.Internal
