import GatesChain1634
import CohenAfter1634

/-! §16.3.4(b). Apply the Cohen comparison to the full iteration
of the positive ending from §16.3.5, before the final real forcing. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
namespace IU1634
universe u

theorem gatesAfter {g : IU1635.Gates K3.{u} K1} (h : IU1635.Hyp K2.{u} K3 K1)
    (hp : IU1635.Preparation K2.{u} K3 K1) (hs : g.Size)
    (hc : g.Closed) (hcc : g.CC) (hw : IU1635.Powers g.Full K2 K3 K1) :
    CohenFacts g.Full := by
  have f := gatesFacts hp hs hc hcc
  have : Nonempty g.Full := f.ne
  exact afterPreparation h f.closed f.preserved f.cc f.size.le hw.1

end IU1634

#print axioms IU1634.gatesAfter
