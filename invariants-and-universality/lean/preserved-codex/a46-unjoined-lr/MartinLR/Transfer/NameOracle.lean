import MartinLR.Transfer.RankOracle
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

variable {K' L' R' F' G' W' P' H' T'' : Fn M}

variable (y : C.o=IU823FO.bit Y) (key : Computes C.o (IU823FO.bit C.K))

namespace Chunks

def code (A : N M → N M → Prop) (i j : N M) := minim (Words.AtRank A i j)

theorem codePC {A : N M → N M → Prop} (p : Check o (fun z => A (lo z) (hi z)))
    (u : Computes o f) (b : ∀ i w, A i w → Level (f i) w) (j : Computes o g) :
    Computes o (fun z => minim (fun w => A z w ∧ tally (A z) w = g z)) := by
  refine leastPC (P:=fun z w => A z w ∧ tally (A z) w = g z) ?_ (lastWordPC u).succ
    (fun i w v => ltS.mpr (level_le _ _ (b i w v.1)))
  apply p.both
  apply Check.eq _ (j.ap ident.left)
  apply tallyPC (T:=fun z => A (lo z)) _ ident.right
  exact (p.pre (ident.left.left.pair ident.right)).congr (fun _ => by rw [lo_cp,hi_cp])

include y key in
theorem namesPC (k : Computes C.o K') (c : Computes C.o a) (q : Computes C.o b)
    (l : Computes C.o F') (z : Computes C.o G') (v : Computes C.o g)
    (i : Computes C.o f) (j : Computes C.o H') :
    Computes C.o (fun r =>
      code (P J O (K' r) (a r) (b r) (F' r) (G' r) (sample (g r))) (f r) (H' r)) := by
  let U := fun r => P J O (K' r) (a r) (b r) (F' r) (G' r) (sample (g r)) (f r)
  apply codePC (A:=U) _ (LPC J O y k c q l z i) (fun _ _ v => listed_level J O v) j
  exact listedPC J O y key (k.ap ident.left) (c.ap ident.left) (q.ap ident.left)
    ((chunkPC c q l).ap ident.left) ((serialPC (fanPC c q) z i).ap ident.left)
    ident.right (v.ap ident.left)

theorem begunPC (k : Computes C.o K') (c : Computes C.o a) (q : Computes C.o b)
    (m : Computes C.o F') (i : Computes C.o f) :
    Check C.o (fun z => Begun J (K' z) (a z) (b z) (F' z) (f z)) := by
  apply Check.congr (P:=fun z => ∃ j, j<J.last (K' z) ∧ Has J (K' z) (a z) (b z)
    (F' z) (f z) j)
  · apply checkSome _ (J.lastPC.ap k)
    exact hasPC J (k.ap ident.left) (c.ap ident.left) (q.ap ident.left) (m.ap ident.left)
      (i.ap ident.left) ident.right
  intro z
  constructor
  · rintro ⟨j,_,h⟩;exact ⟨j,h⟩
  rintro ⟨j,h⟩;exact ⟨j,h.1,h⟩

end Chunks
end Visits
end MartinLR.Transfer
