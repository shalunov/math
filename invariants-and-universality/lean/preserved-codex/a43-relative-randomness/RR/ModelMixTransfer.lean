import RR.ModelRowCollect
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

theorem collected_bound (r : Rays M) (u : Inside f)
    (t : ∀ w, Box n b w →
      ∃ j, Fits h n (f w) j (rowCount B a₀ m j (Path.act r.act w n x)))
    (y : ¬∃ j, loud r b B a₀ m n C j x) :
    times (pow n) (totalWords b n f) ≤
      times (S (S C)) (times (pow h) (volume b n)) := by
  obtain ⟨j,g⟩ := collect r u t
  have e : times (pow n) (walk r b (rowCount B a₀ m j) n x) ≤
      times (S C) (times (pow j) (volume b n)) :=
    (total _ _).resolve_right (fun s => y ⟨j,.inr s⟩)
  apply strip_power j
  apply ll g
  apply ll (left_mono (pow h) (monoL _ e))
  rw [timesS (S C),times_add (pow h),times_add (pow j)]
  exact Or.inl (by ac_rfl)

theorem transfer (r : Rays M) (z : ev (ninth M) ≤ d) (u : JointCap B a₀ m n C)
    (D : Real M → Prop) (f : Real M → Fn M)
    (p : ∀ x, D x → Inside (f x))
    (t : ∀ x, D x → ∀ w, Box n (eight (pow d)) w →
      ∃ j, Fits h n (f x w) j (rowCount B a₀ m j (Path.act r.act w n x))) :
    Thin (fun x => D x ∧ ¬ times (pow n) (totalWords (eight (pow d)) n (f x)) ≤
      times (S (S C)) (times (pow h) (volume (eight (pow d)) n))) (ev n) := by
  apply (joint_walk z u r).sub
  exact fun x a => Classical.byContradiction fun y =>
    a.2 (collected_bound r (p x a.1) (t x a.1) y)

end Energy

end Shift
end Lottery
end Listing
end RR.Internal
