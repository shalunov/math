import RR.ModelMovedThin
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

open Path
variable {B : Real M → Prop} {d b : N M}

def walkLoss (r : Rays M) (d : N M) (B : Real M → Prop) (n : N M) (x : Real M) :=
  ∃ w, labels w n (pow d) ∧ B (Path.act r.act w n x)

theorem walkLossD (r : Rays M) (d : N M) (u : Region M B) : ChoiceDef M (walkLoss r d B) := by
  intro Γ A I X i x
  apply D.exN
  let j := Num.norm (V.last A)
  exact (Trial.labelsD j i.up _).and (u (actD r.actD j i.up x.up))

theorem walk_price (r : Rays M) (u : Region M B) (t : Thin B (plus b (times n d))) :
    Thin (walkLoss r d B n) b := by
  let K := plus b (times n d)
  apply D.ind (r:=fun i => ∀ a, plus a (times i d) = K → Thin (walkLoss r d B i) a)
    _ _ _ n b rfl
  · apply D.allN
    let i := (Num.norm (V.root M)).up
    let a := Num.norm (V.last (base M))
    apply D.imp ((a.add (timesD i (Num.const _))).eq (Num.const _))
    apply D.exR
    exact IU821FO.costD (walkLossD r d u) i.up a.up (RV.view (V.last _))
  · intro a h
    rw [times0,p0] at h
    rw [h]
    apply t.sub
    rintro x ⟨w,_,e⟩
    rwa [act0 r.actD] at e
  intro i ih a h
  have j : plus (plus a d) (times i d) = K := by
    rw [timesS] at h
    exact Eq.trans (by ac_rfl) h
  apply (moved_thin r (ih _ j)).sub
  rintro x ⟨w,v,e⟩
  obtain ⟨y,l,p⟩ := first_step r w i x
  refine ⟨look w 0,v 0 (ltS.mpr (zle _)),y,?_,p ▸ e⟩
  intro j h
  rw [l j h]
  exact v _ (ss.mpr h)

end Energy

end Shift
end Lottery
end Listing
end RR.Internal
