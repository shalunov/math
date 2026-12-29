import RR.ModelStripeJoint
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

open Reading Path
variable {B V₀ a₀ : Real M} {b d h C w l : N M} {I K : Γ → N M} {X Z : Γ → Real M}

open Trial
variable {α β γ δ ε ι : Fn M} {p q R : Op M} {g : Real M → Real M}

variable {J : Bi M} {G : Real M → Prop} {t v : N M}

variable {E A₀ : Real M} {o : N M}

theorem cross_caps (s : Separates J v i E A₀) (y : Thin (OpenAt E 0) n)
    (u : Rectifies B (sample v) (lo v) E A₀ 1) (a : Rectifies V₀ (sample v) 0 E A₀ 0)
    (j w : N M) :
    times (pow n) (plus (times (pow (ev w)) (jointCost B (sample v) (lo v) j))
      (times (pow (ev j)) (jointCost V₀ (sample v) 0 w))) ≤
    times (S (pow n)) (times (pow (ev j)) (pow (ev w))) := by
  have p := ll (left_mono (pow (ev w)) (stripe_price u j)) (stripe_larger E A₀ 1 j w)
  have q := ll (left_mono (pow (ev j)) (stripe_price a w)) (stripe_larger E A₀ 0 w j)
  rw [comm w] at q
  apply ll (left_mono _ (sum_mono p q))
  rw [pow_mul,show plus (ev j) (ev w) = ev (plus j w) from by unfold ev;ac_rfl]
  exact stripe_overlap s _ y

theorem block_one (a : Real M) (m : N M) : amt universeSet a m m = 1 := by
  apply Card.value
  apply Card.one (a:=Cyl a m)
  intro w
  constructor
  · rintro ⟨x,rfl,v,_⟩
    exact (cyl_eq v).symm
  rintro rfl
  exact ⟨a,rfl,fun _ _ => rfl,trivial⟩

theorem block_total (a : Real M) (u : m ≤ w) :
    times (pow m) (stretch (amt universeSet a m w) w) = pow (ev w) := by
  have h : times (pow m) (amt universeSet a m w) = pow w := by
    obtain ⟨l,rfl⟩ := apart u
    rw [amt,size_scale (blockR (univR M) _ _) (blockL (univL m) a (refl _))]
    change times (pow m) (stretch (amt universeSet a m m) l) = _
    rw [block_one,←pow_mul]
    rfl
  rw [←power_left,Grid.chain,times_comm (pow m),←Grid.chain,h,pow_mul]
  rfl

theorem normalize_slack (a : Real M) (u : m ≤ w) (b k y : N M) :
    Slack b k (stretch (amt universeSet a m w) w) y ↔
    plus (times (pow (plus (plus m b) k)) y) (pow (ev w)) ≤
      times (pow k) (pow (ev w)) := by
  have z := block_total a u
  unfold Slack
  rw [←power_left k,←power_left b,←power_left k]
  have l : ∀ p q, p ≤ q ↔ times (pow m) p ≤ times (pow m) q :=
    fun _ _ => ⟨left_mono _,strip_power m⟩
  rw [l,times_add,z,←pow_mul,←pow_mul,←z]
  apply iff_of_eq
  ac_rfl

end Energy

end Shift
end Lottery
end Listing
end RR.Internal
