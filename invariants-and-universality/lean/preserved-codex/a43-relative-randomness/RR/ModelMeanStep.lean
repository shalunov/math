import RR.ModelVariance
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

theorem neighbor_mass (c : Coins m) (u : Measured F) (v : Window k F)
    (a : ∀ i, i < n → r.Reaches i k c.width) :
    mass c (neighbor r n F) = times n (mass c F) := by
  have y : Scalar (fun i => pull r i F) := fun i x => u (r.actD i x)
  have h : Measured (neighbor r n F) := Scalar.row (neighborD r u) n
  have e := edge_in c r u (constM 1)
  rw [←times_one (mass c _),←one_cross c h,neighbor,dot_partial c y (constM _)]
  exact sigma_eq e (inside_const (mass c F)) (fun i t => by
    rw [one_cross c (pullM r i u),times_one,recode_mass c u v (a i t)])

theorem var_step (c : Coins m) (u : Measured F) (v : Window k F)
    (b : k ≤ c.width) (w : Window c.width (neighbor r n F))
    (a : ∀ i, i < n → r.Reaches i k c.width) (l D : N M) :
    times (times (plus l l) D) (variance c (neighbor r n F)) ≤
    times (plus (times l l) n)
      (plus (variance c (neighbor r n F)) (times (times D D) (variance c F))) := by
  let H := neighbor r n F
  have p : Measured H := Scalar.row (neighborD r u) n
  have sw : Window k (scale D F) := fun x y h => congrArg (times D) (v x y h)
  have t := var_spectral c r (scaleM D u) sw p w n l b (refl _) a
  have i : interaction c r n (scale D F) H = times D (dot c H H) := by
    have aa := edge_in c r (scaleM D u) p
    have bb := edge_in c r u p
    have y : Scalar (fun i => pull r i F) := fun i x => u (r.actD i x)
    change _ = times D (dot c (partialSum (fun i => pull r i F) n) H)
    rw [dot_partial c y p,←sigma_times D bb]
    exact sigma_eq aa (mult_in bb D) (fun _ _ => dot_scale c D (pullM _ _ u) p)
  have hm : mass c (scale D F) = times D (mass c F) := times_mass c D u
  rw [i,hm,var_scale c D u] at t
  apply strip (d:=times (times (plus l l) D) (times m (times (mass c H) (mass c H))))
  rw [←times_add, var_eq c p]
  refine ll (Or.inl (by ac_rfl)) (ll t (Or.inl ?_))
  apply congrArg (fun j => plus j (times (plus (times l l) n)
    (plus (variance c H) (times (times D D) (variance c F)))))
  have e : mass c H = times n (mass c F) := neighbor_mass c u v a
  rw [e]
  ac_rfl

end Energy

end Shift
end Lottery
end Listing
end RR.Internal
