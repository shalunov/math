import RR.ModelWalkCheb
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

variable {b d B C h w L q : N M}

theorem overflow_bound (p : times (times (times (pow w) (times (pow h) L))
      (times (pow w) (times (pow h) L))) q ≤ stretch B (ev n))
    (s : stretch B (times n (fourthPower M)) ≤
      stretch (radiusSq (pow w) (pow h)) (times n (ev d)))
    (e : L = volume (eight (pow d)) n) :
    stretch q (ev n) ≤ pow w := by
  let a := times (pow w) (times (pow h) L)
  have v : pow (times n (ev d)) ≤ times L L := e.symm ▸ vol_square d n
  have z := ll (stretch_mono (ev n) p) (by rw [four_n,stretch_assoc] at s;exact s)
  rw [←power_left,←power_left] at z
  have t : times (times a a) (stretch q (ev n)) ≤ times (times a a) (pow w) := by
    rw [←power_left]
    refine ll (Or.inl (by unfold a;ac_rfl))
      (ll z (ll (Grid.scaled_mono v _) (Or.inl ?_)))
    unfold a radiusSq
    ac_rfl
  unfold a at t
  rw [e,eight_pow,volume_pow, pow_mul,pow_mul,pow_mul] at t
  exact strip_power _ t

theorem mix_tail (u : Measured H) (a : Mix F H d (pow h) n)
    (g : ∀ w l, k ≤ w → GoodList w l →
      times (pow n) (weight w l F) ≤ times C (times (pow w) (pow h))) :
    Thin (overflow H (times (pow h) (volume (eight (pow d)) n)) C n) (ev n) := by
  obtain ⟨j,v,t⟩ := a
  let w := plus k j
  obtain ⟨c,e⟩ := coins_at w
  have b : Window c.width H := by rw [e];exact extend v (leQ _ _)
  have f : GoodList w c.list := by simpa only [GoodList,e] using c.full
  obtain ⟨y,z⟩ := t w c.list (leQ _ _) f
  have h' : times (pow n) (mass c H) ≤
      times C (times (pow w) (times (pow h) (volume (eight (pow d)) n))) := by
    change times _ (weight w c.list H) ≤ _
    rw [y]
    refine ll (Or.inl (by ac_rfl)) (ll (left_mono (volume (eight (pow d)) n)
      (g w c.list (leP _ _) f)) (Or.inl (by ac_rfl)))
  apply Reading.clopen_thin (overflowR u _ _ _) (overflowL b _ _ _)
  have p := overflow_price c u b h'
  rw [e] at p ⊢
  rw [dev_eq u f] at z
  have q : variance (⟨w,c.list,f⟩ : Coins (pow w)) H = variance c H := by rfl
  rw [q] at z
  exact overflow_bound p z rfl

end Energy

end Shift
end Lottery
end Listing
end RR.Internal
