import MartinLR.Recovery.FiberBound
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Reading
noncomputable section
namespace MartinLR.Recovery.Hidden
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3400000
set_option maxRecDepth 4600
variable {x y z r s t b m c U V W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {F G : N M → Real M → Prop}
variable {X Y : Γ → Real M} {I J K : Γ → N M}

open Rounding FirstJump.Coding.Internal
open FirstJump.Majorants.Internal.L2 (list)
open Listing.Lottery.Shift.Energy (ind ind_mass indM point measured_in)
variable {f g : Fn M} {a e d l p q u v N₀ B : N M}
variable {L Q₀ : Γ → N M}
open Signed
variable {H : N M → Real M → N M → Fn M} {m₀ : N M}

/-- The pointwise summand of the actual signed first moment. -/
def changeAt (H : N M → Real M → N M → Fn M) (d w i q n j : N M) :=
  let y := parentAt d w i
  let l := children y d (FirstJump.Coding.Internal.bitAt d w i) (listAt H d w)
  let k := pow (samples d w)
  distance (FirstJump.Coding.Internal.rows H l n q k j)
    (FirstJump.Coding.Internal.rows H (fun _ => y) n q k j)

theorem changeD {E B : Γ → N M} (a : GridDef H) (d : Num A I) (w : Num A J)
    (i : Num A K) (q : Num A L) (n : Num A E) (j : Num A B) :
    Num A (fun z => changeAt H (I z) (J z) (K z) (L z) (E z) (B z)) := by
  let p := parentD d w i
  let k := powerD (samplesD d w)
  exact absD ((rowsD a (kidsD p d (bitAtD d w i) (listD a d w)) n q k).call j)
    ((rowsD a (sameD p) n q k).call j)

def stack (H : N M → Real M → N M → Fn M) (d w m q j i : N M) :=
  accum (fun n => changeAt H d w i q n j) m

theorem stackD {E B : Γ → N M} (a : GridDef H) (d : Num A I) (w : Num A J)
    (m : Num A K) (q : Num A L) (j : Num A B) (i : Num A E) :
    Num A (fun z => stack H (I z) (J z) (K z) (L z) (B z) (E z)) :=
  sumD (F:=fun z n => changeAt H (I z) (J z) (E z) (L z) n (B z))
    m (changeD a d.up w.up i.up q.up (Num.norm (V.last A)) j.up)

theorem stack_sum (a : GridDef H) (d w i q m : N M) :
    accum (fun j => stack H d w m q j i) (pow q) = levels H d w m q i := by
  have h : Matrix M (changeAt H d w i q) := fun n j => changeD a (Num.const _)
    (Num.const _) (Num.const _) (Num.const _) n j
  exact (exchange h m (pow q)).symm

def weights (H : N M → Real M → N M → Fn M) (d m q j : N M) :=
  let w := historyAt H d
  accum (stack H d w m q j) (pow (spanBits d w))

theorem weightD (a : GridDef H) (d : Num A I) (m : Num A J) (q : Num A K) (j : Num A L) :
    Num A (fun z => weights H (I z) (J z) (K z) (L z)) := by
  let w := histD (clockStep (issueD a)) d
  exact sumD (F:=fun z => stack H (I z) (historyAt H (I z)) (J z) (K z) (L z))
    (powerD (spanD d w)) (stackD a d.up w.up m.up q.up j.up (Num.norm (V.last A)))

theorem weights_in (a : GridDef H) (d m q : N M) : Inside (weights H d m q) :=
  graph_exists (weightD a (Num.const _) (Num.const _) (Num.const _) (Num.norm (V.root M)))

theorem weight_sum (a : GridDef H) (d m q : N M) :
    accum (weights H d m q) (pow q) = totalCost H d m q := by
  let w := historyAt H d
  have h : Matrix M (stack H d w m q) := fun j i => stackD a
    (Num.const _) (Num.const _) (Num.const _) (Num.const _) j i
  have e : (fun i => accum (fun j => stack H d w m q j i) (pow q)) = levels H d w m q :=
    funext fun i => stack_sum a d w i q m
  exact (exchange h (pow q) (pow (spanBits d w))).trans (congrArg (fun f =>
    accum f (pow (spanBits d w))) e)
end MartinLR.Recovery.Hidden
