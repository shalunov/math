import RR.ModelEndCost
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

theorem edge_in (c : Coins m) (r : Rays M) (u : Measured F) (p : Measured H) :
    Inside (fun s => dot c (pull r s F) H) :=
  let x := pointD c (Num.norm (V.last (base M)))
  graph_exists (dotD c (f:=fun z => pull r (asN M z) F) (g:=fun _ => H)
    (u (r.actD (Num.norm (V.root M)).up x)) (p x))

theorem priced_in (c : Coins m) (r : Rays M) (u : Measured F) (k l : N M) :
    Inside (fun s => priceEdge c r s l F k) :=
  graph_exists (priceEdgeD c r l k u (Num.norm (V.root M)))

theorem mult_in (u : Inside f) (l : N M) : Inside (fun i => times l (f i)) :=
  graph_exists (timesD (Num.const _) ((FnV.fixed u).call (Num.norm (V.root M))))

theorem priced_total (c : Coins m) (r : Rays M) (u : Measured F) (v : Window k F)
    (a : k ≤ c.width) (b l : N M) :
    sigma b (fun s => priceEdge c r s l F k) ≤
    times (plus (times l l) b) (times (times m m) (dot c F F)) :=
  ll (price_sum c r u (extend v a) a b l) (left_mono _ (endpoint_bound c u v))

def interaction (c : Coins m) (r : Rays M) (b : N M) (F H : Real M → N M) :=
  sigma b (fun s => dot c (pull r s F) H)

theorem spectral_raw (c : Coins m) (r : Rays M) (u : Measured F) (v : Window k F)
    (p : Measured H) (q : Window n H) (b l : N M)
    (g : k ≤ c.width) (z : n ≤ c.width)
    (a : ∀ s, s < b → r.Reaches s k c.width) :
    times (plus l l) (times (times m m) (interaction c r b F H)) ≤
    plus (times b (times (plus l l) (times m (times (mass c F) (mass c H)))))
      (times (plus (times l l) b) (times (times m m) (plus (dot c F F) (dot c H H)))) := by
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
  rw [times_add (times m m),times_add (plus (times l l) b),comm (times (plus (times l l) b) _)]
  exact sum_mono (refl _) (sum_mono (priced_total c r p q z b l) (priced_total c r u v g b l))

theorem cancel_cube (c : Coins m) {a b : N M} (t : times m a ≤ times m b) : a ≤ b := by
  have e : m = pow c.width := c.full.card (look_in c.list) |>.value.symm.trans
    (level_count c.width).value
  rw [e,power_left,power_left] at t
  exact cancel_stretch t

/-- Mixed estimate on an arbitrary internal finite cube. The free parameter
l keeps the bound rational even when there is no chosen square root. -/
theorem spectral (c : Coins m) (r : Rays M) (u : Measured F) (v : Window k F)
    (p : Measured H) (q : Window n H) (b l : N M)
    (g : k ≤ c.width) (z : n ≤ c.width)
    (a : ∀ s, s < b → r.Reaches s k c.width) :
    times (plus l l) (times m (interaction c r b F H)) ≤
    plus (times (plus l l) (times b (times (mass c F) (mass c H))))
      (times (plus (times l l) b) (times m (plus (dot c F F) (dot c H H)))) := by
  apply cancel_cube c
  rw [times_add m]
  refine ll (Or.inl ?_) (ll (spectral_raw c r u v p q b l g z a) (Or.inl ?_))
  · ac_rfl
  apply congr (congrArg plus (by ac_rfl))
  ac_rfl

end Energy

end Shift
end Lottery
end Listing
end RR.Internal
