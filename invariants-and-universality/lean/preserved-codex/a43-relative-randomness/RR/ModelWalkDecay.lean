import RR.ModelWalkWindow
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

variable {B d : N M}

theorem var_cap (c : Coins m) (u : Measured F) (h : ∀ x, F x ≤ B) :
    variance c F ≤ radiusSq m B := by
  have l : dot c F F ≤ times m (times B B) :=
    mass_mono c (F:=fun x => times (F x) (F x)) (H:=constant (times B B))
      (pairM u u) (constM _) (fun x => square_mono (h x))
  apply ll _ (left_mono (times m m) l)
  rw [←var_eq c u]
  exact leQ _ _

theorem var_price {x y w : N M}
    (h : stretch x (times n (fourthPower M)) ≤ stretch w (times n (ev d)))
    (t : times (pow (fourthPower M)) y ≤ times (times (pow d) (pow d)) x) :
    stretch y (times (S n) (fourthPower M)) ≤ stretch w (times (S n) (ev d)) := by
  rw [power_left,pow_mul,power_left] at t
  rw [timesS,timesS,stretch_assoc,stretch_assoc,stretch_swap]
  apply ll (stretch_mono _ t)
  rw [stretch_swap]
  exact stretch_mono _ h



theorem mix_step (l : ev (ninth M) ≤ d) (r : Rays M)
    (p : Measured H) (a : Mix F H d B n) :
    Mix F (neighbor r (eight (pow d)) H) d B (S n) := by
  obtain ⟨i,u,h⟩ := a
  obtain ⟨j,b⟩ := r.reaches_all (eight (pow d)) i
  have e : Measured (neighbor r (eight (pow d)) H) := Scalar.row (neighborD r p) _
  refine ⟨plus i j,extend (neighborW p u b) (leQ _ _),?_⟩
  intro w o s h₀
  let c : Coins (pow w) := ⟨w,o,h₀⟩
  have a₁ : i ≤ c.width := ll (leP _ _) s
  have t : ∀ z, z < eight (pow d) → r.Reaches z i c.width :=
    fun z a => ⟨a₁,fun m v => tll ((b z a).2 m v) (ll (leQ _ _) s)⟩
  obtain ⟨y,q⟩ := h w o a₁ h₀
  constructor
  · change mass c _ = _
    rw [neighbor_mass c p u t,volume,iter_succ _ (vol_step _),←Grid.chain]
    exact congrArg (times _) y
  rw [dev_eq p h₀] at q
  rw [dev_eq e h₀]
  exact var_price q (var_decay c p u a₁ t l)

theorem walk_decay (l : ev (ninth M) ≤ d) (r : Rays M)
    (u : Measured F) (v : Window k F) (h : ∀ x, F x ≤ B) (n : N M) :
    Mix F (walk r (eight (pow d)) F n) d B n := by
  have x : Scalar (walk r (eight (pow d)) F) := walkD r _ u
  apply D.ind (r:=fun i => Mix F (walk r (eight (pow d)) F i) d B i)
    (mixD u x d B (Num.norm (V.root M))) _ _ n
  · rw [walk0]
    refine ⟨k,v,?_⟩
    intro w o _ g
    rw [volume,iter_zero _ (vol_step _),times_comm 1,times_one,times0,times0,
      stretch_zero,stretch_zero,dev_eq u g]
    exact ⟨rfl,var_cap _ u h⟩
  intro i a
  rw [walkS r _ u]
  exact mix_step l r (x.row _) a

end Energy

end Shift
end Lottery
end Listing
end RR.Internal
