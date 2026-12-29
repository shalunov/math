import RR.ModelJointCap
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

theorem loudD (r : Rays M) (b : N M) (B a : Real M) (m n C : N M) :
    ChoiceDef M (loud r b B a m n C) := by
  intro Γ A I X i x
  let v := actD r.actD (Num.norm (V.last A)) (Num.const n) x.up
  let t := wordsD b (X:=fun z w => rowCount B a m (I z) (Path.act r.act w n (X z)))
    (Num.const n) (rowD B a m i.up v)
  exact (timesD (Num.const _) (timesD (powD i) (Num.const _))).le
    (timesD (Num.const _) t)

theorem loud_mono (r : Rays M) (b : N M) (B a : Real M) (m n C : N M) :
    nested (loud r b B a m n C) := by
  intro i j t x h
  have u (i) : Measured (rowCount B a m i) := Scalar.row (rowD _ _ _) _
  have q := walk_compare r (u i) (u j) (fun x => row_larger B a m x t) b n x
  unfold loud overflow at h ⊢
  apply strip_power i
  refine ll (Or.inl (by ac_rfl)) (ll (left_mono (pow j) h) ?_)
  exact ll (Or.inl (by ac_rfl)) (ll (left_mono (pow n) q) (Or.inl (by ac_rfl)))

theorem loud_open (z : ev (ninth M) ≤ d) (B a : Real M) (r : Rays M)
    (n C : N M) (e : m ≤ j) : Overt (loud r (eight (pow d)) B a m n C j) := by
  have y : Measured (rowCount B a m j) := Scalar.row (rowD _ _ _) _
  obtain ⟨k,p,_⟩ := walk_decay z r y (rowL B a e) (row_le B a m j) n
  exact (overflowL p _ _ _).overt

/-- Each stage has the same tail bound, including an internal stage chosen
after seeing the start vertex. -/
theorem joint_walk (z : ev (ninth M) ≤ d) (u : JointCap B a₀ m n C) (r : Rays M) :
    Thin (fun x => ∃ j, loud r (eight (pow d)) B a₀ m n C j x) (ev n) := by
  let D := eight (pow d)
  let P := loud r D B a₀ m n C
  have y : ChoiceDef M (fun i => P (plus m i)) :=
    fun i x => loudD r D B a₀ m n C ((Num.const m).add i) x
  have q : nested P := loud_mono r _ _ _ _ _ _
  have s : nested (fun i => P (plus m i)) := fun h => q (monoR m h)
  have t := union_price y s (fun _ => loud_open z B a₀ r n C (leP _ _))
    (fun _ => loud_thin z u r (leP _ _))
  exact t.sub (fun x ⟨j,h⟩ => ⟨j,q (leQ _ _) x h⟩)

end Energy

end Shift
end Lottery
end Listing
end RR.Internal
