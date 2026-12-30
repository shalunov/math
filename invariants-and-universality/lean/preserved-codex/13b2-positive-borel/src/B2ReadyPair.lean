import B2PairDecision
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

/-- Names, code, chart, and both payoff relations are retained in one instance. -/
def actualPair (M : Presentation O) (g : Generic O S)
    (X π f l R N : (extension M g).obj) :=
  let E := extension M g
  ∃ a Y R₀ γ f₀ A D t B α β T k J Q H,
    Marked E a Y R₀ γ f₀ A D t X ∧ sharpLiteralConstructible E A X ∧
    preservedInput M g A γ B α β T k J Q H ∧
    bothAxes E (sharpMarkedGenericImage M g B) (checkedTail M g J k) (packetValue M g T) Q H ∧
    cutPair E (sharpMarkedGenericImage M g B) (checkedTail M g J k)
      (packetValue M g T) Q H π X f l R N

theorem actualPair.exists [Countable V.obj] {P L U D₀ : V.obj} {φ ψ : Formula}
    (h : hasMarkedTails V) (sys : Construction.System V P L U D₀ φ ψ) (hc : CH V)
    (M : Presentation (internalOrder sys.iter.orderOn))
    (g : Generic (internalOrder sys.iter.orderOn) S)
    {X π : (extension M g).obj} (d : Grid (extension M g) π)
    (e : vertical (extension M g) X) (t : closedTests (extension M g) X) :
    ∃ f l R N, actualPair M g X π f l R N := by
  obtain ⟨a,Y,R₀,γ,f₀,A,D,t₀,B,α,β,T,k,J,Q,H,m,r,p,z⟩ :=
    arbitrary_set_payoff_inputs h sys hc M g X
  obtain ⟨f,l,R,N,j,u⟩ := p.both d (closedTests.project sys hc M g t e)
  exact ⟨f,l,R,N,a,Y,R₀,γ,f₀,A,D,t₀,B,α,β,T,k,J,Q,H,m,r,p,z,j,u⟩

theorem actualPair.graph {X π f l R N : (extension M g).obj}
    (p : actualPair M g X π f l R N) (d : Grid (extension M g) π)
    (b : DyadicAgreement (extension M g)) :
    let E := extension M g
    (∀ r, E.mem r X → ∃ x y, E.mem x (C E) ∧ E.mem y (C E) ∧ r = E.ordered x y) →
    vertical E X → closedTests E X → won E R → won E N → planeBorel E X := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,j⟩ := p
  exact fun a e t r n => j.graph d b a e t ⟨r,n⟩

end IU13B2.Dyadic.InternalTree.Loom
