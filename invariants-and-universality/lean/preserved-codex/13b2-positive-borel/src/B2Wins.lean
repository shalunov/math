import B2ReadyPair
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

/-- Only the two supplied signed games, on the relation undergoing the tests. -/
def twoDecisions (M : Presentation O) (g : Generic O S) :=
  let E := extension M g
  ∀ X, (∀ r, E.mem r X → ∃ x y, E.mem x (C E) ∧ E.mem y (C E) ∧ r = E.ordered x y) →
    vertical E X → closedTests E X → mountedSigns E X →
    ∀ π, Grid E π → ∀ f l R N, actualPair M g X π f l R N → won E R ∧ won E N

theorem twoDecisions.tests [Countable V.obj] {P L U D₀ : V.obj} {φ ψ : Formula}
    (h : hasMarkedTails V) (sys : Construction.System V P L U D₀ φ ψ) (hc : CH V)
    (M : Presentation (internalOrder sys.iter.orderOn))
    (g : Generic (internalOrder sys.iter.orderOn) S)
    (w : twoDecisions M g) : closedBT (extension M g) := by
  intro X a e t
  obtain ⟨π,d⟩ := grid_exists (extension M g)
  obtain ⟨f,l,R,N,p⟩ := actualPair.exists h sys hc M g d e t
  obtain ⟨r,n⟩ := w X a e t (closedTests.project sys hc M g t e) π d f l R N p
  exact p.graph d (dyadic_agreement sys hc M g) a e t r n

end IU13B2.Dyadic.InternalTree.Loom
