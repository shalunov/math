import MartinLR.Transfer.SpacingPrice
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

theorem accept_eq (i n w : N M) (h : Agree T T' (O.clopen.width i)) :
    Accept O i n w T ↔ Accept O i n w T' := by
  simp only [Accept,Clopen.hit,Clopen.raw,cyl_eq h]

theorem prefix_eq (e : Agree T T' (span J O.width k)) (l : j<J.last k) (c n w : N M) :
    prefixMass J O k c n j w T=prefixMass J O k c n j w T' := by
  unfold prefixMass Schedule.score
  apply congrArg (Energy.mass _)
  funext z
  have p : LocalPred M (Cut.mask C.K (cutOf c)) := Cut.maskD _ _
  have v : Agree (fill (Cut.mask C.K (cutOf c)) T z) (fill (Cut.mask C.K (cutOf c)) T' z)
      (O.clopen.width ((J.board k).idAt j)) := by
    intro i h
    rw [fill_bit p,fill_bit p,e _ (tll h (small J O.wPC.1 l))]
  dsimp only
  rw [accept_eq O _ _ _ v]

theorem avg_eq (e : Agree T T' (span J O.width k)) (c q n i w : N M) :
    avg J O k c q n i w T=avg J O k c q n i w T' := by
  have f (T) : Inside (fun j => portion J k c q i j * prefixMass J O k c n j w T) :=
    let j := Num.norm (V.root M)
    graph_exists (timesD (portionD J k c q (Num.const i) j)
      (prefixD J O k c j (Num.const n) (Num.const w) (RV.const T)))
  apply sigma_eq (f T) (f T')
  intro j h
  rw [prefix_eq J O e h]

theorem P_eq (e : Agree T T' (span J O.width k)) (c q l z : N M) :
    P J O k c q l z T=P J O k c q l z T' := by
  funext i w
  simp only [P,words,Listed,totalMass,avg_eq J O e]

theorem names_eq (e : Agree T T' (span J O.width k)) (c q l z : N M) :
    names J O k c q l z T=names J O k c q l z T' := by
  unfold names
  rw [P_eq J O e]

end Chunks
end Visits
end MartinLR.Transfer
