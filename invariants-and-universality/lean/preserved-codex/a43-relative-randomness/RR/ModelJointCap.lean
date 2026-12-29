import RR.ModelJointMean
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

def JointCap (B a : Real M) (m n C : N M) :=
  ∀ w, m ≤ w → times (pow n) (jointCost B a m w) ≤ times C (times (pow w) (pow w))

theorem row_cap (u : JointCap B a₀ m n C) (e : m ≤ j) (v : j ≤ w) (g : GoodList w l) :
    times (pow n) (weight w l (rowCount B a₀ m j)) ≤ times C (times (pow w) (pow j)) := by
  let c : Coins (pow w) := ⟨w,l,g⟩
  have h (i) : Measured (rowCount B a₀ m i) := Scalar.row (rowD _ _ _) _
  have s := mass_mono c (scaleM (pow w) (h j)) (scaleM (pow j) (h w))
    (fun x => row_larger B a₀ m x v)
  change mass c (fun x => times (pow w) (rowCount B a₀ m j x)) ≤
    mass c (fun x => times (pow j) (rowCount B a₀ m w x)) at s
  rw [times_mass c _ (h j),times_mass c _ (h w)] at s
  have t := u w (ll e v)
  rw [joint_weight B a₀ (ll e v) g] at t
  change times _ (mass c (rowCount B a₀ m w)) ≤ _ at t
  change times _ (mass c (rowCount B a₀ m j)) ≤ _
  apply strip_power w
  refine ll (Or.inl (by ac_rfl)) (ll (left_mono (pow n) s) ?_)
  exact ll (Or.inl (by ac_rfl)) (ll (left_mono (pow j) t) (Or.inl (by ac_rfl)))

def loud (r : Rays M) (b : N M) (B a : Real M) (m n C j : N M) :=
  overflow (walk r b (rowCount B a m j) n) (times (pow j) (volume b n)) C n

theorem loud_thin (z : ev (ninth M) ≤ d) (u : JointCap B a₀ m n C)
    (r : Rays M) (e : m ≤ j) :
    Thin (loud r (eight (pow d)) B a₀ m n C j) (ev n) := by
  have y : Measured (rowCount B a₀ m j) := Scalar.row (rowD _ _ _) _
  exact mix_tail (Scalar.row (walkD r _ y) n)
    (walk_decay z r y (rowL B a₀ e) (row_le B a₀ m j) n)
    (fun _ _ v g => row_cap u e v g)

theorem walk_in (r : Rays M) (u : Measured F) (n : N M) (x : Real M) :
    Inside (fun w => F (Path.act r.act w n x)) :=
  graph_exists (u (actD r.actD (Num.norm (V.root M)) (Num.const _) (RV.const _)))

theorem walk_compare (r : Rays M) (u : Measured F) (v : Measured H)
    (p : ∀ x, times i (F x) ≤ times j (H x)) (b n : N M) (x : Real M) :
    times i (walk r b F n x) ≤ times j (walk r b H n x) := by
  rw [walk,walk,←word_times _ _ _ (walk_in r u n x),←word_times _ _ _ (walk_in r v n x)]
  exact word_mono (mult_in (walk_in r u n x) _) (mult_in (walk_in r v n x) _) (fun _ _ => p _)

end Energy

end Shift
end Lottery
end Listing
end RR.Internal
