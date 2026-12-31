import MartinLR.Transfer.ChildWeight
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid MartinLR.Hyp Schedule Schedule.Replay Schedule.Walk
open RR.Internal RR.Internal.Cubical RR.Internal.Listing.Lottery.Shift.Energy
namespace Visits
variable {K X w U Z X₀ Y A₀ Z₀ : Real M} {e i j z k t x v r : N M} {C : Course M} {a b f g o : Fn M}

variable (J : Journal C (join w X) e) (O : Observations Y)
variable {D D' T T' : Real M} {c m u : N M}

open Engine

variable {q l d z' : N M}

theorem partition_sum (v : AtCall J k c x t) (u : Cut.Limit C.K (cutOf c)) (g : Inside f) :
    sigma (pow (Flow.block c (lo x))) (fun i => sigma (J.last k)
      (fun j => portion J k c (lo x) i j*f j)) =
    sigma (J.last k) (fun j => share J k c j*f j) := by
  let W := fun i j => portion J k c (lo x) i j * f j
  have d : Block.Table W := fun i j => timesD (portionD J k c _ i j) ((FnV.fixed g).call j)
  refine Eq.trans (Block.exchange d _ _) ?_
  let n := pow (Flow.block c (lo x))
  have a : Inside (fun j => sigma n (fun i => W i j)) :=
    graph_exists (sigmaD (F:=fun a i => W i (asN M a)) (Num.const _)
      (d (Num.norm (V.last _)) (Num.norm (V.root M)).up))
  apply sigma_eq a (fnProd (shareIn J k c) g)
  intro j h
  have r : Inside (fun i => portion J k c (lo x) i j) :=
    graph_exists (portionD J k c (lo x) (Num.norm (V.root M)) (Num.const j))
  exact (sum_rmul r _ n).trans (congrArg (fun t => t*f j) (sum_portion J h v u))

def component (D T : Real M) (k c q j : N M) :=
  Schedule.score (coins J O k) (Cut.mask C.K (cutOf c)) (valAt J O k (branchAt C c q j 0) D) T

theorem sum_component (v : AtCall J k c x t) (u : Cut.Limit C.K (cutOf c)) (D T : Real M) :
    sigma (pow (Flow.block c (lo x))) (component J O D T k c (lo x)) =
      Schedule.score (coins J O k) (Cut.mask C.K (cutOf c)) (valAt J O k c D) T := by
  let P := Cut.mask C.K (cutOf c)
  let V := O.values (J.board k).idAt D
  let z := coins J O k
  have d : Scalar V := O.scalar (J.board k).idPC.1 D
  have p : LocalPred M P := Cut.maskD _ _
  have w : Inside (fun j => Schedule.score z P (V j) T) :=
    graph_exists (massD z (f:=fun a y => V (asN M a) (fill P T y))
      (d (Num.norm (IU823FO.V.root M)).up (fillD p (RV.const _) (Energy.pointD z (Num.norm
        (IU823FO.V.last _))))))
  change _=Schedule.score z P (weighted (J.last k) (share J k c) V) T
  rw [weighted_score _ p (shareIn J k c) d]
  refine Eq.trans ?_ (partition_sum J v u w)
  apply congrArg (sigma _)
  funext j
  exact weighted_score _ p (shareIn J k _) d _ _

end Visits
end MartinLR.Transfer
