import RR.ModelWordVote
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

def observe (r : Rays M) (R : Op M) (Y : Real M) (v t n i w : N M) (y : Real M) :=
  outside r w n v Y ∨ bitEvent R Y t (Path.encode w n) i y

def markCount (r : Rays M) (c : Coins m) (R : Op M) (Y : Real M) (v t n i w : N M) :=
  size (observe r R Y v t n i w) (depth c t)
def missCount (r : Rays M) (c : Coins m) (R : Op M) (Y : Real M) (v t n i w : N M) :=
  size (fun y => ¬observe r R Y v t n i w y) (depth c t)

theorem outsideD (r : Rays M) (w : Num A I) (n v : N M) (Y : Real M) :
    D A (fun z => outside r (I z) n v Y) := by
  have s := (outside_test r ident (kon n) (kon v))
  exact s.definition w (RV.const _)

theorem observeD (r : Rays M) (R : Op M) (Y : Real M) (v t n i : N M)
    (w : Num A I) (y : RV A X) : D A (fun z => observe r R Y v t n i (I z) (X z)) :=
  (outsideD r w n v Y).or ((bitD (trialD R (RV.const _) (Num.const t)
    (encodeD w (Num.const n)) y) (Num.const _)).eq (Num.const _))

theorem observeR (r : Rays M) (R : Op M) (Y : Real M) (v t n i w : N M) :
    Region M (observe r R Y v t n i w) := fun y => observeD r R Y v t n i (Num.const _) y

theorem observeL (sol : Solves c p q R) (r : Rays M) (Y : Real M) (v t n i w : N M) :
    Local (depth c t) (observe r R Y v t n i w) :=
  fun _ _ a h => h.imp id (bitEventL sol _ _ _ _ _ _ a)

theorem size_inside {T : N M → Real M → Prop} (u : ChoiceDef M T) (n : N M) :
    Inside (fun w => size (T w) n) := by
  apply graph_exists
  apply countD (P:=fun z => slice (T (asN M z)) n)
  apply D.exR
  let y := RV.view (V.last (base M).up)
  exact ((Num.norm (V.last (base M))).up.eq (cylD y (Num.const _))).and
    (u (Num.norm (V.root M)).up.up y)

theorem mark_in (r : Rays M) (c : Coins m) (R : Op M) (Y : Real M) (v t n i : N M) :
    Inside (markCount r c R Y v t n i) :=
  size_inside (T:=observe r R Y v t n i) (fun w y => observeD _ _ _ _ _ _ _ w y) _

theorem miss_in (r : Rays M) (c : Coins m) (R : Op M) (Y : Real M) (v t n i : N M) :
    Inside (missCount r c R Y v t n i) :=
  size_inside (T:=fun w y => ¬observe r R Y v t n i w y)
    (fun w y => (observeD _ _ _ _ _ _ _ w y).neg) _

end Energy

end Shift
end Lottery
end Listing
end RR.Internal
