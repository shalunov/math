import RR.ModelWalkRate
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

def sectionAt (B a : Real M) (m j : N M) (x y : Real M) :=
  Agree a x m ∧ rect B j x y
def rowCount (B a : Real M) (m j : N M) (x : Real M) :=
  size (sectionAt B a m j x) j

theorem sectionD (B a : Real M) (m : N M) (i : Num A I) (x : RV A X) (y : RV A Z) :
    D A (fun t => sectionAt B a m (I t) (X t) (Z t)) :=
  (agreeD (RV.const _) x (Num.const _)).and (rectD (RV.const _) i x y)

theorem sectionR (B a : Real M) (m j : N M) (x : Real M) : Region M (sectionAt B a m j x) :=
  fun y => sectionD B a m (Num.const _) (RV.const _) y

theorem sectionL (B a : Real M) (m j : N M) (x : Real M) : Local j (sectionAt B a m j x) :=
  fun _ _ h t => ⟨t.1,rect_local (fun _ _ => rfl) h t.2⟩

theorem rowSliceD (B a : Real M) (m : N M) (j : Num A I) (x : RV A X) (w : Num A K) :
    D A (fun t => slice (sectionAt B a m (I t) (X t)) (I t) (K t)) := by
  apply D.exR
  let y := RV.view (V.last A)
  exact (w.up.eq (cylD y j.up)).and (sectionD B a m j.up x.up y)

theorem rowD (B a : Real M) (m : N M) : Scalar (rowCount B a m) := by
  intro Γ A I X i x
  exact countD (P:=fun t => slice (sectionAt B a m (I t) (X t)) (I t))
    (rowSliceD B a m i.up x.up (Num.norm (V.last _)))

theorem section_move (v : m ≤ j) (e : Agree x z j) (s : sectionAt B a₀ m j x y) :
    sectionAt B a₀ m j z y :=
  ⟨fun i t => (s.1 i t).trans (e _ (tll t v)),rect_local e (fun _ _ => rfl) s.2⟩

theorem rowL (B a : Real M) (v : m ≤ j) : Window j (rowCount B a m j) := by
  intro x y e
  apply congrArg (fun P => size P j)
  funext z
  exact propext ⟨section_move v e,section_move v (fun _ h => (e _ h).symm)⟩

theorem row_le (B a : Real M) (m j : N M) (x : Real M) :
    rowCount B a m j x ≤ pow j :=
  size_max (sectionR _ _ _ _ _) _

end Energy

end Shift
end Lottery
end Listing
end RR.Internal
