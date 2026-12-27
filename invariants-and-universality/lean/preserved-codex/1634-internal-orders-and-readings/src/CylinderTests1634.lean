import WeightName1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet
universe u
variable {M : ZFSet.{u}}

open MixedBV.Ground MixedBV.Ground.Relative

/- The actual generic positive entries code the stage tests. Each
input and output is a subset of omega in the same extension. -/
variable {A : Type (u+1)} {e : Env M A} (U : Space M)
    {j w d z o x y a c m n W : A → ZFSet.{u}}

def Lit (w d z o x y a : ZFSet.{u}) :=
  ∃ j ∈ w, ∃ b ∈ d, (a = tuple z j b ∧ (j ∈ x ↔ b = o)) ∨
    (a = tuple o j b ∧ (j ∈ y ↔ b = o))

def Hit (w d z o c x y : ZFSet.{u}) := ∀ a ∈ c, Lit w d z o x y a

def ClosedPiece (M w d z o W n m x y : ZFSet.{u}) :=
  ¬ ∃ c ∈ M, tuple n m c ∈ W ∧ Hit w d z o c x y

def StageTest (M w d z o W n x y : ZFSet.{u}) :=
  ∃ m ∈ w, ClosedPiece M w d z o W n m x y

def litTest (hw : Slot e w) (hd : Slot e d) (hz : Slot e z) (ho : Slot e o)
    (hx : Slot e x) (hy : Slot e y) (ha : Slot e a) :
    Test e (fun v => Lit (w v) (d v) (z v) (o v) (x v) (y v) (a v)) :=
  Test.someIn U hw (Test.someIn U hd.up
    (((tupleIs U hz.up.up Slot.new.up Slot.new ha.up.up).and
      ((Test.mem Slot.new.up hx.up.up).iff (Test.eq Slot.new ho.up.up))).or
      ((tupleIs U ho.up.up Slot.new.up Slot.new ha.up.up).and
        ((Test.mem Slot.new.up hy.up.up).iff (Test.eq Slot.new ho.up.up)))))

def hitTest (hw : Slot e w) (hd : Slot e d) (hz : Slot e z) (ho : Slot e o)
    (hc : Slot e c) (hx : Slot e x) (hy : Slot e y) :
    Test e (fun v => Hit (w v) (d v) (z v) (o v) (c v) (x v) (y v)) :=
  Test.every U hc (litTest U hw.up hd.up hz.up ho.up hx.up hy.up Slot.new)

def stageTest (hw : Slot e w) (hd : Slot e d) (hz : Slot e z) (ho : Slot e o)
    (hW : Slot e W) (hn : Slot e n) (hx : Slot e x) (hy : Slot e y) :
    Test e (fun v => StageTest M (w v) (d v) (z v) (o v) (W v) (n v) (x v) (y v)) :=
  Test.someIn U hw (Test.ex
    ((tupleTest U hn.up.up Slot.new.up Slot.new hW.up.up).and
      (hitTest U hw.up.up hd.up.up hz.up.up ho.up.up Slot.new hx.up.up hy.up.up))).not

def Word (M w d z o W x y t : ZFSet.{u}) :=
  ∀ n ∈ w, n ∈ t ↔ StageTest M w d z o W n x y

def wordTest {t : A → ZFSet.{u}} (hw : Slot e w) (hd : Slot e d) (hz : Slot e z) (ho : Slot e o)
    (hW : Slot e W) (hx : Slot e x) (hy : Slot e y) (ht : Slot e t) :
    Test e (fun v => Word M (w v) (d v) (z v) (o v) (W v) (x v) (y v) (t v)) :=
  Test.every U hw ((Test.mem Slot.new ht.up).iff
    (stageTest U hw.up hd.up hz.up ho.up hW.up Slot.new hx.up hy.up))

def OnSquare (M w d z o W p t : ZFSet.{u}) :=
  ∃ x ∈ M, ∃ y ∈ M, p = pair x y ∧ Word M w d z o W x y t

def squareTest {p t : A → ZFSet.{u}} (hw : Slot e w) (hd : Slot e d) (hz : Slot e z) (ho : Slot e o)
    (hW : Slot e W) (hp : Slot e p) (ht : Slot e t) :
    Test e (fun v => OnSquare M (w v) (d v) (z v) (o v) (W v) (p v) (t v)) :=
  Test.ex (Test.ex ((Test.pairIs U Slot.new.up Slot.new hp.up.up).and
    (wordTest U hw.up.up hd.up.up hz.up.up ho.up.up hW.up.up Slot.new.up Slot.new ht.up.up)))


end IU1634.Internal
