import MartinLR.Transfer.MeshGraph

/-! The approximating graph is definable and depends on just the
indicated finite rectangle of each array. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 360000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid RR.Internal.Cubical BitOrder
namespace CDF
variable {c x z u v n m j : N M} {f : Fn M} {a b y t r : Real M}

namespace Kernel
variable {k l T r s i h : N M} {H : N M → Fn M} {g : Fn M}
  {I J K L : Γ → N M}

namespace Mesh
variable {b m w a : N M} {F : Γ → Fn M} {W X : Γ → N M}

variable {Z Y : Γ → Real M} {R B C D : Real M}

theorem flatRowD (n : N M) (k : Num A I) (u : FnV A F) (x : Num A K) :
    Num A (fun z => flat (pow n) (pow (I z)) (fun j _ => pow n*F z j) (K z)) := by
  let r := Energy.powD k
  let a := Num.norm (V.last A)
  let b := Num.norm (V.last A.up)
  apply sigmaD (F:=fun z i => sigma (pow (I z)) (fun j =>
    if i*pow (I z)+j = K z then pow n*F z i else 0)) (Num.const _)
  apply sigmaD (A:=A.up) (F:=fun z j => if asN M z.2*pow (I z.1)+j = K z.1 then
    pow n*F z.1 (asN M z.2) else 0) r.up
  exact Num.cond (((timesD a.up r.up.up).add b).eq x.up.up)
    (timesD (Num.const _) (u.up.up.call a.up)) (Num.const _)

theorem meshD (h n : N M) (d : Inside f) (r : RV A Z) (y : RV A Y) (k : Num A I) :
    IU823FO.D A (fun z => AtMesh h n f (Z z) (Y z) (I z)) := by
  let i := Num.norm (V.last A)
  have u : FnV A.up (fun z => node h n f (Y z.1) (asN M z.2)) :=
    (layerD h (pow n) d i.s).up.call
      ((timesD (packD (Num.const n) y.up i) (Num.const _)).up.add (Num.norm (V.last A.up)))
  let s := (Num.const n).add k.up
  exact D.allN ((i.lt (Num.const _)).imp (cellD (sigmaD (Num.const _) u)
    (flatRowD n k.up.up u.up (Num.norm (V.last A.up)))
    (rankD (laneD i r.up) s) (rankD (laneD i y.up) s)))

theorem row_local (v : i<h) (p : Agree R C (cp h n)) :
    rank (lane i R) n=rank (lane i C) n := by
  apply rank_agree
  intro j l
  rw [lane_bit,lane_bit]
  exact p _ (cp_lt (tll (strictR _ l) (monoL _ (le_of_lt v))))

theorem prefix_local (v : i<h) (p : Agree R C (cp h (n+k))) :
    pack n R i=pack n C i :=
  local_pack (p.mono (le_of_lt (cp_lt
    (llt (monoR i (leP _ _)) (by rw [comm i,comm h]; exact strictR _ v)))))

theorem keep (p : Agree R C (cp h (n+k))) (q : Agree B D (cp h (n+k)))
    (a : AtMesh h n f R B k) : AtMesh h n f C D k := by
  intro i v
  have y : node h n f B i=node h n f D i := by
    unfold node
    rw [prefix_local v q]
  unfold held
  rw [←row_local v p,←row_local v q,←y]
  exact a i v

end Mesh
end Kernel
end CDF
end MartinLR.Transfer
