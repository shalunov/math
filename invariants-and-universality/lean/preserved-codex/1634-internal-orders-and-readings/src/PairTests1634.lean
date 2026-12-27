import InstructionTests1634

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

variable {A : Type (u+1)} {e : Env M A} (U : Space M)
    {i j b n u v c d x y t r a s f p z o : A → ZFSet.{u}}

def AtCoord (M z o t i x : ZFSet.{u}) :=
  ∃ y ∈ M, (i = z ∧ t = pair x y) ∨ (i = o ∧ t = pair y x)

def coordTest (hz : Slot e z) (ho : Slot e o) (ht : Slot e t) (hi : Slot e i) (hx : Slot e x) :
    Test e (fun w => AtCoord M (z w) (o w) (t w) (i w) (x w)) :=
  Test.ex (((Test.eq hi.up hz.up).and (Test.pairIs U hx.up Slot.new ht.up)).or
    ((Test.eq hi.up ho.up).and (Test.pairIs U Slot.new hx.up ht.up)))

def Avoid (M z o b t c : ZFSet.{u}) :=
  ∃ i ∈ M, ∃ j ∈ M, ∃ a ∈ M, tuple i j a ∈ c ∧
    ∃ x ∈ M, AtCoord M z o t i x ∧ ∃ y ∈ M, y ≠ a ∧ pair (pair x j) y ∈ b

def avoidTest (hz : Slot e z) (ho : Slot e o) (hb : Slot e b) (ht : Slot e t) (hc : Slot e c) :
    Test e (fun w => Avoid M (z w) (o w) (b w) (t w) (c w)) :=
  Test.ex (Test.ex (Test.ex ((tupleTest U Slot.new.up.up Slot.new.up Slot.new hc.up.up.up).and
    (Test.ex ((coordTest U hz.up.up.up.up ho.up.up.up.up ht.up.up.up.up Slot.new.up.up.up
      Slot.new).and (Test.ex ((Test.eq Slot.new Slot.new.up.up).not.and
        (tripleTest U Slot.new.up Slot.new.up.up.up Slot.new hb.up.up.up.up.up))))))))

def Apart (M z o b i s : ZFSet.{u}) :=
  ∀ n ∈ M, ∀ m ∈ M, ∀ t ∈ M, ∀ c ∈ M, tuple n m t ∈ s → tuple n m c ∈ i →
    Avoid M z o b t c

def apartTest (hz : Slot e z) (ho : Slot e o) (hb : Slot e b) (hi : Slot e i) (hs : Slot e s) :
    Test e (fun w => Apart M (z w) (o w) (b w) (i w) (s w)) :=
  Test.all (Test.all (Test.all (Test.all
    ((tupleTest U Slot.new.up.up.up Slot.new.up.up Slot.new.up hs.up.up.up.up).imp
      ((tupleTest U Slot.new.up.up.up Slot.new.up.up Slot.new hi.up.up.up.up).imp
        (avoidTest U hz.up.up.up.up ho.up.up.up.up hb.up.up.up.up Slot.new.up Slot.new))))))

def Permits (M z o f r p d : ZFSet.{u}) :=
  RecordParts M d fun b i s =>
    Functional M b ∧ Past M f r p d s ∧ Apart M z o b i s

def permitsTest (hz : Slot e z) (ho : Slot e o) (hf : Slot e f)
    (hr : Slot e r) (hp : Slot e p) (hd : Slot e d) :
    Test e (fun w => Permits M (z w) (o w) (f w) (r w) (p w) (d w)) :=
  partsTest U (F := fun w b i s =>
    Functional M b ∧ Past M (f w) (r w) (p w) (d w) s ∧ Apart M (z w) (o w) b i s) hd
    ((functionalTest U Slot.new.up.up).and
      ((pastTest U hf.up.up.up hr.up.up.up hp.up.up.up hd.up.up.up Slot.new).and
        (apartTest U hz.up.up.up ho.up.up.up Slot.new.up.up Slot.new.up Slot.new)))

def PairLe (M O : ZFSet.{u}) := OnPairs M (fun p d q e => pair p q ∈ O ∧ RecordLe M d e)

def pairTest (ho : Slot e o) (hp : Slot e p) (hd : Slot e d) :
    Test e (fun w => PairLe M (o w) (p w) (d w)) :=
  onPairsTest U (F := fun w p d q e => pair p q ∈ o w ∧ RecordLe M d e) hp hd
    ((Test.edge U Slot.new.up.up.up Slot.new.up ho.up.up.up.up).and
      (recordTest U Slot.new.up.up Slot.new))


end IU1634.Internal
