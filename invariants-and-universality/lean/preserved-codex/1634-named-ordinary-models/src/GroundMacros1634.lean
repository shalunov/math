import ValuationMap1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable {A : Type (u+1)} {e : Env M A} (U : Space M) {x y z t C O R p : A → ZFSet.{u}}

def testNested (hx : Slot e x) (hy : Slot e y) (hz : Slot e z) (ht : Slot e t) :
    Test e (fun v => pair (x v) (pair (y v) (z v)) ∈ t v) := by
  apply (Test.ex ((Test.pairIs U hy.up hz.up Slot.new).and
    (Test.edge U hx.up Slot.new ht.up))).iff_of
  intro v hv
  constructor
  · rintro ⟨u,_,hu,h⟩
    dsimp only at hu h
    rwa [hu] at h
  exact fun h => ⟨_,U.pairing (hy.inside hv) (hz.inside hv),rfl,h⟩

def testCert (hc : Slot e C) (hx : Slot e x) : Test e (fun w => Cert M (C w) (x w)) :=
  (Test.ex (Test.and (Test.mem hx.up Slot.new)
      (Test.every U Slot.new (Test.every U Slot.new (Test.someIn U Slot.new.up.up (Test.someIn U hc.up.up.up.up (Test.pairIs U Slot.new.up Slot.new Slot.new.up.up)))))))

def testSide (hc : Slot e C) (ho : Slot e O) (hr : Slot e R)
    (hp : Slot e p) (hx : Slot e x) (hy : Slot e y) :
    Test e (fun w => EqFormula.Side M (C w) (O w) (R w) (p w) (x w) (y w)) :=
  (Test.all (Test.every U hc.up (Test.imp (Test.edge U Slot.new.up Slot.new hx.up.up)
        (Test.every U hc.up.up (Test.imp (Test.edge U Slot.new hp.up.up.up ho.up.up.up)
            (Test.imp (Test.edge U Slot.new Slot.new.up ho.up.up.up)
              (Test.every U hc.up.up.up (Test.imp (Test.edge U Slot.new Slot.new.up ho.up.up.up.up)
                  (Test.someIn U hc.up.up.up.up (Test.ex (Test.someIn U hc.up.up.up.up.up.up (Test.and (Test.edge U Slot.new.up.up Slot.new.up.up.up ho.up.up.up.up.up.up.up)
                          (Test.and (Test.edge U Slot.new.up Slot.new hy.up.up.up.up.up.up.up)
                            (Test.and (Test.edge U Slot.new.up.up Slot.new ho.up.up.up.up.up.up.up)
                              (testNested U Slot.new.up.up Slot.new.up.up.up.up.up.up Slot.new.up hr.up.up.up.up.up.up.up)))))))))))))))

def testFE (hc : Slot e C) (ho : Slot e O)
    (hp : Slot e p) (hx : Slot e x) (hy : Slot e y) :
    Test e (fun w => EqFormula.Forced M (C w) (O w) (p w) (x w) (y w)) :=
  (Test.ex (Test.and (Test.every U hc.up (Test.all (Test.all (Test.imp (testNested U Slot.new.up.up Slot.new.up Slot.new Slot.new.up.up.up)
              (Test.and (testSide U hc.up.up.up.up ho.up.up.up.up Slot.new.up.up.up Slot.new.up.up Slot.new.up Slot.new)
                (testSide U hc.up.up.up.up ho.up.up.up.up Slot.new.up.up.up Slot.new.up.up Slot.new Slot.new.up))))))
      (testNested U hp.up hx.up hy.up Slot.new)))

def testFM (hc : Slot e C) (ho : Slot e O)
    (hp : Slot e p) (hx : Slot e x) (hy : Slot e y) :
    Test e (fun w => DecisionFormula.Member M (C w) (O w) (p w) (x w) (y w)) :=
  (Test.every U hc (Test.imp (Test.edge U Slot.new hp.up ho.up)
      (Test.someIn U hc.up (Test.and (Test.edge U Slot.new Slot.new.up ho.up.up)
          (Test.ex (Test.someIn U hc.up.up.up (Test.and (Test.edge U Slot.new.up Slot.new hy.up.up.up.up)
                (Test.and (Test.edge U Slot.new.up.up Slot.new ho.up.up.up.up)
                  (testFE U hc.up.up.up.up ho.up.up.up.up Slot.new.up.up hx.up.up.up.up Slot.new.up)))))))))

end IU1634.Internal
