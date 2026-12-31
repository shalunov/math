import MartinLR.Transfer.ChunkStart
import MartinLR.Transfer.PredictionBound
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 410000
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

variable {β n w' : N M}

namespace Chunks
variable {I U' V' L' H' B' : Γ → N M} {R' : Γ → Real M} {b₀ u₀ r₀ : N M}

def totalMass (k c q m b u : N M) (T : Real M) :=
  sigma m (fun i => avg J O k c q (len J O k c q m b) (b*m+i) u T)

def Listed (k c q m b u : N M) (T : Real M) :=
  m*(R J k c q*Q J O k)<(plan c q).inverse*totalMass J O k c q m b u T

theorem totalD (k c q m : N M) (b : Num A B') (u : Num A U') (r : RV A R') :
    Num A (fun z => totalMass J O k c q m (B' z) (U' z) (R' z)) :=
  sigmaD (F:=fun z i => avg J O k c q (len J O k c q m (B' z)) (B' z*m+i) (U' z) (R' z))
    (Num.const _) (avgD J O k c q (lenD J O k c q m b).up
      (((timesD b (Num.const _)).up).add (Num.norm (V.last _))) u.up r.up)

theorem listedD (k c q m : N M) (b : Num A B') (u : Num A U') (r : RV A R') :
    IU823FO.D A (fun z => Listed J O k c q m (B' z) (U' z) (R' z)) :=
  (Num.const _).lt (timesD (Num.const _) (totalD J O k c q m b u r))

theorem total_cap (H : Catalogue w) (u : TLe (join w X) Y) (a' : TLe A₀ Y)
    (y : C.o=IU823FO.bit Y) (v : AtCall J k c x t) (l : Cut.Limit C.K (cutOf c))
    (m b n : N M) (T : Real M) :
    let O := J.observer H u a' y
    sigma n (fun w => totalMass J O k c (lo x) m b w T) ≤
      m*(R J k c (lo x)*((plan c (lo x)).H*Q J O k)) := by
  intro O
  let F := fun i w => avg J O k c (lo x) (len J O k c (lo x) m b) (b*m+i) w T
  have d : Block.Table F :=
    fun i w => avgD J O k c _ (Num.const _) ((Num.const _).add i) w (RV.const _)
  refine ll (.inl (Block.exchange (Block.Table.flip d) n m)) ?_
  exact sum_cap (Block.Table.sums d n) (fun i _ => avg_cap J H u a' y v l _ _ n T)

theorem pass (d : Inside f) (n p t : N M) :
    p*tally (fun w => p<t*f w) n ≤ t*sigma n f := by
  let a := fun w => Grid.bit (M:=M) (p<t*f w)
  have v : Inside a := graph_exists (Grid.bitD
    ((Num.const _).lt (timesD (Num.const _) ((FnV.fixed d).call (Num.norm (V.root M))))))
  rw [←show sigma n a=tally (fun w => p<t*f w) n from tally_eq _ _,
    ←sum_lmul p v,←sum_lmul t d]
  apply sigma_mono (fnProd (inside_const _) v) (fnProd (inside_const _) d)
  intro i _
  dsimp only [a,Grid.bit]
  split
  · rename_i h
    rw [show p*1=p by grind]; exact le_of_lt h
  rw [show p*0=0 by grind]
  exact zle _

theorem quota (p : Grid.Plan M) : p.inverse*p.H ≤ Rates.ranks p.s := by
  have u : Rates.ranks p.s = pow (2*p.s) := by
    unfold Rates.ranks
    simp only [←Counting.mul_eq,Limit.mul_bridge]
    rfl
  rw [u]
  unfold Plan.inverse Grid.Plan.H

  rw [←powPlus]
  exact Grid.mpow (Grid.slack (2*p.id+p.r+p.h+16) (by unfold Grid.Plan.s;grind))

theorem list_cap (H : Catalogue w) (u : TLe (join w X) Y) (a' : TLe A₀ Y)
    (y : C.o=IU823FO.bit Y) (v : AtCall J k c x t) (l : Cut.Limit C.K (cutOf c))
    (p : 0<m) (b n : N M) (T : Real M) :
    tally (fun w => Listed J (J.observer H u a' y) k c (lo x) m b w T) n ≤
      Rates.ranks (plan c (lo x)).s := by
  let O := J.observer H u a' y
  let r := R J k c (lo x)
  let t := Q J O k
  let g := plan c (lo x)
  have d : Inside (fun w => totalMass J O k c (lo x) m b w T) :=
    graph_exists (totalD J O k c _ m (Num.const _) (Num.norm (V.root M)) (RV.const _))
  apply ll _ (quota g)
  apply dropL (mul_pos p (mul_pos (show 0<r from pow_pos _) (show 0<t from pow_pos _)))
  apply ll (pass d n (m*(r*t)) g.inverse)
  apply ll (mul_lle _ (total_cap J H u a' y v l m b n T))
  exact .inl (show g.inverse*(m*(r*(g.H*t)))=m*(r*t)*(g.inverse*g.H) by grind)

end Chunks
end Visits
end MartinLR.Transfer
