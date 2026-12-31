import MartinLR.Transfer.AcceptOracle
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

theorem listed_level (v : Listed J O k c q m i w' T) :
    Level (len J O k c q m i) w' := by
  apply Classical.byContradiction
  intro h
  have no (j : N M) (T : Real M) : Grid.bit (M:=M) (Accept O j (len J O k c q m i) w' T)=0 :=
    Grid.bit_ne (fun ⟨x,_,_,e⟩ => h ⟨_,e.symm⟩)
  have u : totalMass J O k c q m i w' T=0 := by
    simp only [totalMass,avg,prefixMass,Schedule.score,Energy.mass,no,sum_const]
    simp only [show ∀ x : N M, x*0=0 by intros;grind,sum_const]
  unfold Listed at v
  rw [u,show ∀ x : N M, x*0=0 by intros;grind] at v
  exact lt0 _ v

theorem slotPC (n : Computes o a) (i : Computes o f) :
    Computes o (fun z => slot (a z) (f z)) :=
  (Check.lt i.prev n).choose i.prev n.prev

theorem serialPC (n : Computes o a) (z : Computes o b) (i : Computes o f) :
    Computes o (fun s => serial (a s) (b s) (f s)) :=
  (mulPC z n).add (slotPC n i)

theorem chunkPC (c : Computes o a) (q : Computes o b) (l : Computes o f) :
    Computes o (fun i => chunk (a i) (b i) (f i)) :=
  (geometryPC c q).width l

theorem fanPC (c : Computes o a) (q : Computes o b) :
    Computes o (fun i => fan (a i) (b i)) :=
  (geometryPC c q).fan

include y in
theorem LPC (k : Computes C.o K') (c : Computes C.o a) (q : Computes C.o b)
    (l : Computes C.o F') (z : Computes C.o G') (i : Computes C.o f) :
    Computes C.o (fun u => L J O (K' u) (a u) (b u) (F' u) (G' u) (f u)) :=
  lenPC J O y k c q (chunkPC c q l) (serialPC (fanPC c q) z i)

include y key in
theorem listedPC (k : Computes C.o K') (c : Computes C.o a) (q : Computes C.o b)
    (m : Computes C.o F') (i : Computes C.o f) (u : Computes C.o L') (v : Computes C.o g) :
    Check C.o (fun z => Listed J O (K' z) (a z) (b z) (F' z) (f z) (L' z) (sample (g z))) := by
  let l := lenPC J O y k c q m i
  apply Check.lt (mulPC m (mulPC (basePC J k c q) (powerPC (spanPC J k (wPC O y)))))
  apply mulPC (reciprocalPC c b)
  apply MartinLR.Weighted.sigmaPC (F:=fun z j => avg J O (K' z) (a z) (b z)
    (len J O (K' z) (a z) (b z) (F' z) (f z)) (f z*F' z+j) (L' z) (sample (g z))) m
  exact avgPC J O y key (k.ap ident.left) (c.ap ident.left) (q.ap ident.left)
    (l.ap ident.left) (((mulPC i m).ap ident.left).add ident.right) (u.ap ident.left)
    (v.ap ident.left)

end Chunks
end Visits
end MartinLR.Transfer
