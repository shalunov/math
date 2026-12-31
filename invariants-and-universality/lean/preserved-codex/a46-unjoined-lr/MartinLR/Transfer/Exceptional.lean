import MartinLR.Transfer.DrawPrice
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 370000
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

variable {I W B : Γ → N M} {X' Y' : Γ → Real M}

def ErrorAt (h : Inside a) (k c q : N M) (T : Real M) :=
  Limit.Error (plan c q) (data J O h T k c q) (R J k c q) (Q J O k)

theorem sampledVar (k c q : N M) (d : RV A X') (t : RV A Y') (i : Num A I) (b : Num A B) :
    Num A (fun z => resampled J O (X' z) (Y' z) k c q (I z) (B z)) := by
  let j := Num.norm (V.last A)
  apply sigmaD (F:=fun z j => portion J k c q (I z) j *
    wordMass J O k (B z) j (Cyl (X' z) (lengthAt J O k j)) (Y' z)) (Num.const _)
  exact timesD (portionD J k c q i.up j)
    (wordD J O k b.up j (cylD d.up ((FnV.fixed (lenIn J O k)).call j)) t.up)

theorem erasedVar (h : Inside a) (k c q : N M) (d : RV A X') (t : RV A Y') (i : Num A I) :
    Num A (fun z => erased J O a (X' z) (Y' z) k c q (I z)) := by
  let u := (FnV.fixed C.run.disp.1).call ((Num.const (cutOf c)).cp
    (((FnV.fixed h).call i).hi.lo.lo.cp ((FnV.fixed h).call i).hi.lo))
  have m : Num A (fun z => ownMass J O a (X' z) (Y' z) k c q (I z)) := by
    simp only [ownMass,branchCut]
    exact sampledVar J O k c q d t i u.pred.hi.s
  exact Num.cond ((Num.const _).lt (timesD (Num.const _) m)) (Num.const _)
    (sampledVar J O k c q d t i (Num.const _))

theorem weightVar (h : Inside a) (k c q : N M) (t : RV A Y') (i : Num A I) (w : Num A W) :
    Num A (fun z => (data J O h (Y' z) k c q).book.weight (I z) (W z)) := by
  let j := (Num.norm (V.last A)).up
  let b := Num.norm (V.last A.up)
  exact Grid.flatD (V:=fun z => (data J O h (Y' z) k c q).payload (I z)) _ _
    (timesD (portionD J k c q i.up.up j)
      (wordD J O k (Num.const _) j b t.up.up)) w

theorem traceVar (h : Inside a) (k c q : N M) (t : RV A Y') (i : Num A I) (w : Num A W) :
    Num A (fun z => (data J O h (Y' z) k c q).book.trace (I z) (W z)) := by
  let b := Num.norm (V.last A.up)
  exact Grid.flatD (V:=fun z => (data J O h (Y' z) k c q).witness (lo (I z)) (W z)) _ _
    (Num.cond (w.up.up.lt i.lo.up.up)
      (erasedVar J O h k c q (sampleD b) t.up.up w.up.up) (Num.const _)) i.hi


theorem billVar (h : Inside a) (k c q v r n : N M) (L : Layout M) (t : RV A Y')
    (i : Num A I) (j : Num A B) (w : Num A W) :
    Num A (fun z => L.bill (data J O h (Y' z) k c q).book v r n (I z) (B z) (W z)) :=
  timesD (weightVar J O h k c q t i j) (Grid.bitD (L.failedD v r n
    (F:=fun z => (data J O h (Y' z) k c q).book.trace (cp (I z) (B z)))
    (traceVar J O h k c q t.up (i.cp j).up (Num.norm (V.last _))) w))

theorem chargeVar (h : Inside a) (k c q v r n : N M) (L : Layout M) (t : RV A Y')
    (i : Num A I) (w : Num A W) :
    Num A (fun z => L.charge (data J O h (Y' z) k c q).book v r n (I z) (W z)) :=
  sigmaD (F:=fun z j => L.bill (data J O h (Y' z) k c q).book v r n (I z) j (W z))
    (Num.const (J.last k*capacity J O k))
    (billVar J O h k c q v r n L t.up i.up (Num.norm (V.last A)) w.up)

theorem debtVar (h : Inside a) (k c q v r n : N M) (L : Layout M) (t : RV A Y')
    (w : Num A W) :
    Num A (fun z => L.debt (data J O h (Y' z) k c q).book v r n (W z)) :=
  sigmaD (F:=fun z i => L.charge (data J O h (Y' z) k c q).book v r n i (W z))
    (Num.const L.size) (chargeVar J O h k c q v r n L t.up (Num.norm (V.last A)) w.up)

theorem exceptionVar (h : Inside a) (k c q : N M) (t : RV A Y') (w : Num A W) :
    IU823FO.D A (fun z => ErrorAt J O h k c q (Y' z) (W z)) :=
  let p := plan c q
  let v := R J k c q*Q J O k
  (collD p.layout.sharedD (Num.const p.trials) w).or
    ((Num.const (4*(p.layout.size*v))).lt (timesD (Num.const p.inverse)
      (debtVar J O h k c q v p.inverse p.trials p.layout t w)))

end Visits
end MartinLR.Transfer
