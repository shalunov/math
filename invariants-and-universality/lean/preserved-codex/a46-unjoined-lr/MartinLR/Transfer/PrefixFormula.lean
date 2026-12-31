import MartinLR.Transfer.OutcomeFormula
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


open MartinLR.Grid MartinLR.Hyp Schedule Schedule.Replay Schedule.Walk
open RR.Internal RR.Internal.Cubical RR.Internal.Listing.Lottery.Shift.Energy
namespace Visits
variable {K X w U Z X₀ Y A₀ Z₀ : Real M} {e i j z k t x v r : N M} {C : Course M} {a b f g o : Fn M}

variable (J : Journal C (join w X) e) (O : Observations Y)
variable {D D' T T' : Real M} {c m u : N M}

open Engine

variable {q l d z' : N M}

variable {β n w' : N M}

namespace Book
variable {y a' b' i' j' : N M}

open Chunks Spacing
variable {s p h u₀ : N M}

variable {I H U' B' : Γ → N M} {R' : Γ → Real M}

variable {B : Catalogue w} (v : TLe (join w X) Y) (v' : TLe A₀ Y) (y' : C.o=IU823FO.bit Y)
variable (eq : C.g = lists B.rows X)



variable {R₀ R₁ : Real M} {b₀ d₀ y₀ p₀ p₁ : N M}
variable {σ : N M} {Sig : Γ → N M}

variable {k' c' x' t' l' u' s' r' : N M}
namespace Slots
variable {K' L' R'' F' G' W' P' H' T'' N' : Fn M}
open Register Register.Sequence
variable {m' n' q' : N M}
open CDF.Kernel
variable (key : Computes C.o (IU823FO.bit C.K))
variable {S' U'' : Fn M}
namespace Forecast
variable {R R'₀ : Real M} {R₂ R₃ : Γ → Real M} {δ : Fn M} {V' : N M → Move M}
variable {R₄ R₅ : Γ → Real M}
variable {d₁ x₁ : Real M} {E : Real M → Prop} {e₁ : N M}
variable (L : Reports.Slots x₁ d₁ E e₁)
open IU8114.Finite

theorem stampD (t : RV A R₂) (m : Num A I) :
    Num A (fun i => Joint.stamp L (R₂ i) (I i)) :=
  let s := (FnV.fixed L.lenPC.1).call m
  let b := (FnV.fixed L.readPC.1).call (m.cp (cylD t s))
  Num.cond (b.lt s) b (Num.const _)

theorem signD (t : RV A R₂) (m : Num A I) :
    Num A (fun i => Joint.sign L (R₂ i) (I i)) :=
  IU821FO.bitD t ((FnV.fixed L.posPC.1).call m)

theorem historyD (v : Computes o (IU823FO.bit K)) (m : Num A I)
    (t : RV A R₂) (r : RV A R₃) (y : RV A R₄) :
    IU823FO.D A (fun i => History K (Joint.stamp L (R₂ i)) (Joint.sign L (R₂ i))
      (I i) (R₃ i) (R₄ i)) := by
  let j := Num.norm (IU823FO.V.last A)
  let g := valueD (stampD L t.up j) r.up y.up
  let l := Num.norm (IU823FO.V.last A.up)
  let u := Num.norm (IU823FO.V.last A.up.up)
  let p := valueD (stampD L t.up.up.up u) r.up.up.up y.up.up.up
  apply IU823FO.D.allN
  apply (j.le m.up).imp
  apply (liveD g).imp
  apply ((j.lt m.up).imp (mapsD v g.hi (signD L t.up j) r.up y.up)).and
  apply IU823FO.D.allN
  apply (earlierD g.hi.up l).imp
  apply IU823FO.D.imp
  · exact IU823FO.D.allN ((u.lt j.up.up).imp (touchesD p l.up).neg)
  exact equalD (laneD l r.up.up) (laneD l y.up.up)

def guess (F : Real M) (p m w : N M) := Settling.guess F p (L.clock (L.len m)) w

def Offer (K R F : Real M) (p name w d : N M) :=
  ∃ m, L.pos m=lo w ∧ ∃ Y,
    History K (Joint.stamp L (sample w)) (Joint.sign L (sample w)) m R Y ∧
    let z := value (Joint.stamp L (sample w) m) R Y
    live z ∧ tagOf (hi z)=name ∧ Possible K R (guess L F p m w) (hi z) d

def bid (K R F : Real M) (p name w : N M) :=
  let q := Offer L K R F p name w
  if ∃ d, q d then minim q else 0

theorem offerD (v : Computes o (IU823FO.bit K)) (R F : Real M)
    (p : Num A I) (g : Num A H) (w : Num A U') (d : Num A B') :
    IU823FO.D A (fun i => Offer L K R F (I i) (H i) (U' i) (B' i)) := by
  let m := Num.norm (IU823FO.V.last A)
  let y := RV.view (IU823FO.V.last A.up)
  let t := sampleD w.up.up
  let z := valueD (stampD L t m.up) (RV.const R) y
  let a := (FnV.fixed L.clockPC.1).call ((FnV.fixed L.lenPC.1).call m.up)
  apply IU823FO.D.exN
  apply (((FnV.fixed L.posPC.1).call m).eq w.up.lo).and
  apply IU823FO.D.exR
  exact (historyD L v m.up t (RV.const _) y).and ((liveD z).and
    (((tagD z.hi).eq g.up.up).and
      (possibleD v (RV.const _) (Settling.guessD F p.up.up a w.up.up) z.hi d.up.up)))

theorem bidD (v : Computes o (IU823FO.bit K)) (R F : Real M)
    (p : Num A I) (g : Num A H) (w : Num A U') :
    Num A (fun i => bid L K R F (I i) (H i) (U' i)) := by
  let q := fun i => Offer L K R F (I i) (H i) (U' i)
  have y : IU821FO.Family A q :=
    offerD L v R F p.up g.up w.up (Num.norm (IU823FO.V.last A))
  exact Num.cond (IU823FO.D.exN (r:=q) y) (minD (P:=q) y) (Num.const 0)

theorem bidIn (v : Computes o (IU823FO.bit K)) (R F : Real M) (p g : N M) :
    Inside (bid L K R F p g) :=
  graph_exists (bidD L v R F (Num.const _) (Num.const _) (Num.norm (IU823FO.V.root M)))

end Forecast

end Slots
end Book
end Visits
end MartinLR.Transfer
