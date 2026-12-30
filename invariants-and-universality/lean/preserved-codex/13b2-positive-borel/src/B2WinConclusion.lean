import B2TestReduction
import IU13BLineValid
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

open IU13B.ModelBT

/-- Any valid internal complete ordered field can be used, with the same
topology and event algebra for both applications. -/
theorem closedBT.lineConsequences (h : closedBT V) {L : Line V} (l : L.Valid)
    (top : ∀ U, V.mem U T ↔ L.Open U) (s : Generated V L.X T B) :
    L.RealBT T B ∧ L.KernelBT T B ∧ L.TotalBT B :=
  ⟨h.lineTests l top s,Line.both_consequences l top s (h.lineTests l top s)⟩

theorem closedBT.printedTests (h : closedBT V) : Conclusion V := by
  obtain ⟨L,l⟩ := Line.Cuts.line V
  obtain ⟨T,B,top,s⟩ := line_events V L
  exact (conclusion_iff_tests V).mpr ⟨h.cantorTests,L,l,T,B,top,s,h.lineTests l top s⟩

theorem twoDecisions.conclusion [Countable V.obj] {P L U D₀ : V.obj} {φ ψ : Formula}
    (h : hasMarkedTails V) (sys : Construction.System V P L U D₀ φ ψ) (hc : CH V)
    (M : Presentation (internalOrder sys.iter.orderOn))
    (g : Generic (internalOrder sys.iter.orderOn) S)
    (w : twoDecisions M g) :
    sameWorldBT (extension M g) ∧ IU13B.ModelBT.Conclusion (extension M g) := by
  have b := w.tests h sys hc M g
  exact ⟨b.in_one_model,b.printedTests⟩

end IU13B2.Dyadic.InternalTree.Loom
