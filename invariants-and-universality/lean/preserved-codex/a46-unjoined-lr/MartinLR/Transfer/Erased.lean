import MartinLR.Transfer.WordMass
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

variable {β n w' : N M}

def lengthAt (k j : N M) := O.n ((J.board k).idAt j)

theorem lenIn (k : N M) : Inside (lengthAt J O k) :=
  fnComp (f:=O.n) (g:=(J.board k).idAt) O.nPC.1 (J.board k).idPC.1

def capacity (k : N M) :=
  S (sigma (J.last k) (fun j => lastWord (lengthAt J O k j)))

theorem capacity_ok (j' : j<J.last k) :
    lastWord (lengthAt J O k j) < capacity J O k := by
  have u := (lastWordPC (ident : Computes C.o _)).1
  exact ltS.mpr (MartinLR.Weighted.summand
    (fnComp (f:=lastWord) (g:=lengthAt J O k) u (lenIn J O k)) j')

def resampled (D T : Real M) (k c q i β : N M) :=
  sigma (J.last k) (fun j => portion J k c q i j *
    wordMass J O k β j (Cyl D (lengthAt J O k j)) T)

theorem termIn (D T : Real M) (k c q i β : N M) :
    Inside (fun j => portion J k c q i j *
      wordMass J O k β j (Cyl D (lengthAt J O k j)) T) := by
  let j := Num.norm (V.root M)
  exact graph_exists (timesD (portionD J k c q (Num.const i) j)
    (wordD J O k (Num.const _) j (cylD (RV.const _) ((FnV.fixed (lenIn J O k)).call j))
      (RV.const _)))

theorem resampledD {I B : Γ → N M} {W : Γ → Real M} (T : Real M) (k c q : N M)
    (d : RV A W) (i : Num A I) (b : Num A B) :
    Num A (fun z => resampled J O (W z) T k c q (I z) (B z)) := by
  let j := Num.norm (V.last A)
  apply sigmaD (F:=fun z j => portion J k c q (I z) j *
    wordMass J O k (B z) j (Cyl (W z) (lengthAt J O k j)) T) (Num.const _)
  exact timesD (portionD J k c q i.up j)
    (wordD J O k b.up j (cylD d.up ((FnV.fixed (lenIn J O k)).call j)) (RV.const _))

theorem resampled_eq (D T : Real M) (k c q i β z : N M) :
    Schedule.score (coins J O k) (Cut.mask C.K β) (valAt J O k (branchAt C c q i z) D) T =
      resampled J O D T k c q i β := by
  change Schedule.score _ _ (weighted _ (share J k (branchAt C c q i z)) _) _ = _
  rw [weighted_score _ (Cut.maskD C.K β) (shareIn J k _) (O.scalar (J.board k).idPC.1 D),
    child_share]
  rfl

def ownMass (a : Fn M) (D T : Real M) (k c q i : N M) :=
  resampled J O D T k c q i (cutOf (branchAt C c q i (a i)))

def erased (a : Fn M) (D T : Real M) (k c q i : N M) :=
  if R J k c q * Q J O k < 16*(plan c q).inverse * ownMass J O a D T k c q i then 0
  else resampled J O D T k c q i (cutOf c)

theorem erased_iff (a : Fn M) (D T : Real M) (k c q i : N M) :
    Fails J O D T k (branchAt C c q i (a i)) ↔
      R J k c q * Q J O k < 16*(plan c q).inverse * ownMass J O a D T k c q i := by
  rw [Fails,child_price,threshold_child,resampled_eq]
  rfl

theorem erasedD (h : Inside a) {I : Γ → N M} {W : Γ → Real M} (T : Real M)
    (k c q : N M) (d : RV A W) (i : Num A I) :
    Num A (fun z => erased J O a (W z) T k c q (I z)) := by
  let u := (FnV.fixed C.run.disp.1).call ((Num.const (cutOf c)).cp
    (((FnV.fixed h).call i).hi.lo.lo.cp ((FnV.fixed h).call i).hi.lo))
  have m : Num A (fun z => ownMass J O a (W z) T k c q (I z)) := by
    simp only [ownMass,branchCut]
    exact resampledD J O T k c q d i u.pred.hi.s
  exact Num.cond ((Num.const _).lt (timesD (Num.const _) m)) (Num.const _)
    (resampledD J O T k c q d i (Num.const _))

def data (h : Inside a) (T : Real M) (k c q : N M) : Tables M where
  leaves := J.last k
  words := capacity J O k
  weight := portion J k c q
  len := fun _ => lengthAt J O k
  prob := fun _ j w => wordMass J O k (cutOf c) j w T
  score := fun D => erased J O a D T k c q
  wD := fun i j => portionD J k c q i j
  lD := fun _ j => (FnV.fixed (lenIn J O k)).call j
  pD := fun _ j w => wordD J O k (Num.const _) j w (RV.const _)
  sD := fun d i => erasedD J O h T k c q d i

end Visits
end MartinLR.Transfer
