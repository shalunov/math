import GroundRecords1634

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

def tuple (x y z : ZFSet.{u}) := pair x (pair y z)

def tupleTest (hx : Slot e x) (hy : Slot e y) (hz : Slot e z) (hr : Slot e r) :
    Test e (fun w => tuple (x w) (y w) (z w) ∈ r w) := by
  apply (Test.ex ((Test.pairIs U hy.up hz.up Slot.new).and
    (Test.edge U hx.up Slot.new hr.up))).iff_of
  intro w hw
  constructor
  · rintro ⟨d,_,hd,h⟩
    dsimp only at hd h
    rwa [hd] at h
  exact fun h => ⟨_,U.pairing (hy.inside hw) (hz.inside hw),rfl,h⟩

def RecordParts (M d : ZFSet.{u})
    (F : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop) :=
  ∃ b ∈ M, ∃ i ∈ M, ∃ j ∈ M, d = tuple b i j ∧ F b i j

def tupleIs (hx : Slot e x) (hy : Slot e y) (hz : Slot e z) (hr : Slot e r) :
    Test e (fun w => r w = tuple (x w) (y w) (z w)) := by
  apply (Test.ex ((Test.pairIs U hy.up hz.up Slot.new).and
    (Test.pairIs U hx.up Slot.new hr.up))).iff_of
  intro w hw
  constructor
  · rintro ⟨d,_,hd,h⟩
    dsimp only at hd h
    rwa [hd] at h
  exact fun h => ⟨_,U.pairing (hy.inside hw) (hz.inside hw),rfl,h⟩

def partsTest {F : A → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop} (hd : Slot e d)
    (h : Test e.more.more.more (fun w => F w.2.2.2 w.2.2.1 w.2.1 w.1)) :
    Test e (fun w => RecordParts M (d w) (F w)) :=
  Test.ex (Test.ex (Test.ex ((tupleIs U Slot.new.up.up Slot.new.up Slot.new hd.up.up.up).and h)))

def Bound (M s n : ZFSet.{u}) :=
  ∀ a ∈ s, ∃ i ∈ n, ∃ x ∈ M, a = pair i x

def boundTest (hs : Slot e s) (hn : Slot e n) : Test e (fun w => Bound M (s w) (n w)) :=
  Test.every U hs (Test.someIn U hn.up (Test.ex (Test.pairIs U Slot.new.up Slot.new Slot.new.up.up)))

def Contains (M r d n a : ZFSet.{u}) :=
  ∃ q ∈ M, pair a q ∈ r ∧ RecordLe M d q ∧ RecordParts M q
    (fun _ i j => Bound M i n ∧ Bound M j n)

def containsTest (hr : Slot e r) (hd : Slot e d) (hn : Slot e n) (ha : Slot e a) :
    Test e (fun w => Contains M (r w) (d w) (n w) (a w)) :=
  Test.ex ((Test.edge U ha.up Slot.new hr.up).and ((recordTest U hd.up Slot.new).and
    (partsTest U (e := e.more) (F := fun w _ i j => Bound M i (n w.2) ∧ Bound M j (n w.2)) Slot.new
      ((boundTest U Slot.new.up hn.up.up.up.up).and (boundTest U Slot.new hn.up.up.up.up)))))

def Functional (M b : ZFSet.{u}) :=
  ∀ x ∈ M, ∀ y ∈ M, ∀ z ∈ M, pair x y ∈ b → pair x z ∈ b → y = z

def functionalTest (hb : Slot e b) : Test e (fun w => Functional M (b w)) :=
  Test.all (Test.all (Test.all ((Test.edge U Slot.new.up.up Slot.new.up hb.up.up.up).imp
    ((Test.edge U Slot.new.up.up Slot.new hb.up.up.up).imp (Test.eq Slot.new.up Slot.new)))))

def Past (M f r p d s : ZFSet.{u}) :=
  ∀ n ∈ M, ∀ m ∈ M, ∀ t ∈ M, tuple n m t ∈ s →
    ∃ a ∈ M, pair (pair p t) a ∈ f ∧ Contains M r d n a

def pastTest (hf : Slot e f) (hr : Slot e r) (hp : Slot e p) (hd : Slot e d) (hs : Slot e s) :
    Test e (fun w => Past M (f w) (r w) (p w) (d w) (s w)) :=
  Test.all (Test.all (Test.all ((tupleTest U Slot.new.up.up Slot.new.up Slot.new hs.up.up.up).imp
    (Test.ex ((tripleTest U hp.up.up.up.up Slot.new.up Slot.new hf.up.up.up.up).and
      (containsTest U hr.up.up.up.up hd.up.up.up.up Slot.new.up.up.up Slot.new))))))


end IU1634.Internal
