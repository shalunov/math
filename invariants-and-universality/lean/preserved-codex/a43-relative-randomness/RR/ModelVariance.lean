import RR.ModelUniformTail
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

/-- The centered squared norm, scaled by the square of the sample size. -/
def variance (c : Coins m) (F : Real M → N M) :=
  norm c (scale m F) (constant (mass c F))

theorem var_end (c : Coins m) (v : Window k F) : endpoint c F k = variance c F := by
  rw [endpoint,full_cond c v,z_cond,variance]

theorem var_eq (c : Coins m) (u : Measured F) :
    plus (times m (times (mass c F) (mass c F))) (variance c F) =
      times (times m m) (dot c F F) := by
  have g := norm_eq c (scaleM m u) (constM (mass c F))
  rw [dot_scaled c m u u,dot_comm c (scale m F) (constant _),end_dot c u,fixed_dot,
    add_assoc,comm (times (times m m) _)] at g
  exact cancel g

theorem var_scale (c : Coins m) (q : N M) (u : Measured F) :
    variance c (scale q F) = times (times q q) (variance c F) := by
  have h : scale m (scale q F) = scale q (scale m F) := funext fun x => by
    unfold scale
    ac_rfl
  have hm : mass c (scale q F) = times q (mass c F) := times_mass c q u
  rw [variance,h,hm,variance,←norm_scale c q (scaleM m u) (constM _)]
  rfl

theorem var_spectral (c : Coins m) (r : Rays M) (u : Measured F) (v : Window k F)
    (p : Measured H) (q : Window n H) (b l : N M)
    (g : k ≤ c.width) (z : n ≤ c.width)
    (a : ∀ s, s < b → r.Reaches s k c.width) :
    times (plus l l) (times (times m m) (interaction c r b F H)) ≤
    plus (times b (times (plus l l) (times m (times (mass c F) (mass c H)))))
      (times (plus (times l l) b) (plus (variance c H) (variance c F))) := by
  let e := times (plus l l) (times m (times (mass c F) (mass c H)))
  have i := edge_in c r u p
  have j := priced_in c r p n l
  have d := priced_in c r u k l
  have t := sigma_mono (n:=b) (mult_in (mult_in i (times m m)) (plus l l))
    (inside_add (inside_const e) (inside_add j d))
    (fun s h => edge_scalar c u v p q (a s h) z l)
  rw [sigma_times _ (mult_in i _),sigma_times _ i,
    sigma_add (inside_const e) (inside_add j d),sigma_add j d] at t
  apply ll t
  rw [times_add (plus (times l l) b),←var_end c v,←var_end c q]
  exact sum_mono (refl _) (sum_mono (price_sum c r p (extend q z) z b l)
    (price_sum c r u (extend v g) g b l))

end Energy

end Shift
end Lottery
end Listing
end RR.Internal
