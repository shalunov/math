import RR.ModelSparseMass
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

variable {E : Real M → Prop} {d : N M}

def ninth (M : Model.{u}) := plus (fourthPower M) (fifthPower M)
theorem ninth_width (b : N M) (h : ninth M ≤ b) : fourthPower M ≤ b :=
  ll (leP _ _) h

theorem power_width (b d : N M) (h : ninth M ≤ b) (y : primaryWidth b ≤ d) :
    ev (ninth M) ≤ d := by
  have t : ninth M ≤ plus (S (S b)) (fifthPower M) :=
    ll h (ll (.inr (next _)) (ll (.inr (next _)) (leP _ _)))
  exact ll (sum_mono t t) y

theorem row_cost {x D m l : N M} (h : times l x ≤ m) (k : N M) :
    times (plus l l) (times (eight D) (times x k)) ≤
      times (times (pow (fourthPower M)) D) (times m k) := by
  have t := left_mono (times (pow (fourthPower M)) D) (Grid.scaled_mono h k)
  apply ll _ t
  rw [eight_times,fourthPower,pow_next,add_times,add_times,add_times]
  exact Or.inl (by ac_rfl)

theorem ninth_coefficient (v : ev (ninth M) ≤ d) :
    plus (times (pow (ninth M)) (pow (ninth M))) (eight (pow d)) ≤
      times (pow (fourthPower M)) (pow d) := by
  rw [pow_mul,eight_times,fourthPower,pow_next,add_times]
  apply sum_mono _ (refl _)
  rw [pow_mul]
  exact Radius.pow_mono (ll v (leQ _ _))

theorem sparse_interaction (c : Coins m) (r : Rays M) (u : Region M E) (v : Local c.width E)
    (f : Measured F) (p : Measured H) (t : Supported E F) (h : Supported E H)
    (w : Window k F) (z : Window c.width H) (b : k ≤ c.width)
    (a : ∀ s, s < eight (pow d) → r.Reaches s k c.width)
    (l : ev (ninth M) ≤ d) (g : Thin E (ninth M)) :
    times (pow (fifthPower M)) (interaction c r (eight (pow d)) F H) ≤
      times (pow d) (plus (dot c F F) (dot c H H)) := by
  let K := plus (dot c F F) (dot c H H)
  have o : times (pow (ninth M)) (size E c.width) ≤ m := by
    rw [power_left]
    exact ll (clopen_price u v g)
      (Or.inl ((level_count c.width).value.symm.trans (c.full.card (look_in c.list)).value))
  have y := spectral c r f w p z (eight (pow d)) (pow (ninth M)) b (refl _) a
  have y₁ := ll (left_mono (plus (pow (ninth M)) (pow (ninth M)))
    (left_mono (eight (pow d)) (sparse_pair c u v f p t h))) (row_cost o K)
  have x := ll y (sum_mono y₁ (Grid.scaled_mono (ninth_coefficient l) (times m K)))
  apply strip_power (fifthPower M)
  apply cancel_cube c
  have e : plus (pow (ninth M)) (pow (ninth M)) =
      times (pow (fifthPower M)) (pow (fifthPower M)) := by
    rw [pow_mul,←pow_next,ninth,show S (plus (fourthPower M) (fifthPower M)) =
      plus (fifthPower M) (fifthPower M) from by rw [comm,fifthPower,ps]]
  rw [e,←add_times,←add_times,←pow_next] at x
  unfold K at x
  exact ll (Or.inl (by ac_rfl)) (ll x (Or.inl (by unfold fifthPower;ac_rfl)))

end Energy

end Shift
end Lottery
end Listing
end RR.Internal
