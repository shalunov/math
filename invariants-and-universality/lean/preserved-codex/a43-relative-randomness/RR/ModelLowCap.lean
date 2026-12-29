import RR.ModelCrossCaps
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

theorem cross_aux {D Y W T L x y : N M}
    (h : times D (plus (times W x) (times Y y)) ≤ times (S D) (times Y W))
    (u : times T Y ≤ plus (times D x) Y) (a : D = plus T L) :
    times Y (times D y) ≤ times Y (times (S (S L)) W) := by
  apply strip (d:=times W (times T Y))
  apply ll (monoL _ (left_mono W u))
  apply ll _ (ll (monoL (times Y W) h) _)
  · rw [times_add,times_add]
    exact Or.inl (by ac_rfl)
  rw [timesS,timesS,timesS,a,add_times,times_add,times_add]
  exact Or.inl (by ac_rfl)

def widthOf (v i s : N M) := plus (plus (lo v) (precision i)) s
def complementUnits (v i s : N M) := cut (pow (widthOf v i s)) (pow s)

theorem units_eq (v i s : N M) :
    pow (widthOf v i s) = plus (pow s) (complementUnits v i s) := by
  have l : pow s ≤ pow (widthOf v i s) := Radius.pow_mono (leQ _ _)
  obtain ⟨k,h⟩ := apart l
  rw [complementUnits,h,cut_plus]

theorem low_cap (ad : AD M) (u : BiD J) (h : ¬High J i (sample v) (lo v)) (s : N M) :
    ∃ V₀, EnclosesTrue J v i V₀ ∧ JointCap V₀ (sample v) 0 (widthOf v i s)
      (S (S (complementUnits v i s))) := by
  obtain ⟨E,C,t,p⟩ := pair_split ad u v i (widthOf v i s)
  obtain ⟨B,a⟩ := rectify (sample v) (lo v) E C 1
  obtain ⟨V₀,g⟩ := rectify (sample v) 0 E C 0
  have l : ∃ j, times (pow s) (pow (ev j)) ≤
      plus (times (pow (widthOf v i s)) (jointCost B (sample v) (lo v) j)) (pow (ev j)) := by
    apply Classical.byContradiction
    intro e
    apply h
    refine ⟨B,s,admits_false p a,fun j y => ?_⟩
    apply (normalize_slack _ y _ _ _).mpr
    exact (total _ _).resolve_right (fun w => e ⟨j,.inr w⟩)
  obtain ⟨j,y⟩ := l
  refine ⟨V₀,admits_true p g,fun w _ => ?_⟩
  rw [pow_mul]
  exact strip_power (ev j) (cross_aux (cross_caps p t a g j w) y (units_eq v i s))

end Energy

end Shift
end Lottery
end Listing
end RR.Internal
