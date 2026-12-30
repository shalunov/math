import B2ExactCutChoice
import B2FinalWorld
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

/-- A single chart and two actual table decisions per tested relation.
The two tables can come from distinct retained cuts of that block. -/
def winsOnTests (V : ZFCModel.{0}) :=
  ∀ X, (∀ r, V.mem r X → ∃ x y, V.mem x (C V) ∧ V.mem y (C V) ∧ r = V.ordered x y) →
    vertical V X → closedTests V X →
    ∃ I J P₀ Q H π f l R N, Grid V π ∧ longBlocks V J ∧
      cutPair V I J P₀ Q H π X f l R N ∧
      someCutWin V I J P₀ Q H π X f l R N R ∧
      someCutWin V I J P₀ Q H π X f l R N N

theorem winsOnTests.conclusion (h : winsOnTests V) (a : DyadicAgreement V) :
    sameWorldBT V ∧ IU13B.ModelBT.Conclusion V := by
  have p : closedBT V := by
    intro X b e t
    obtain ⟨_,_,_,_,_,_,_,_,_,_,d,s,q,r,n⟩ := h X b e t
    exact q.plane d a b e t s r n
  exact ⟨p.in_one_model,p.printedTests⟩

theorem finalDecisions.fromPrepared [Countable V.obj] {P L U D₀ : V.obj} {φ ψ : Formula}
    (h : allLiteralTails V) (sys : Construction.System V P L U D₀ φ ψ) (hc : CH V)
    (M : Presentation (internalOrder sys.iter.orderOn))
    (g : Generic (internalOrder sys.iter.orderOn) S)
    (w : finalDecisions M g) : winsOnTests (extension M g) := by
  intro X a e t
  obtain ⟨π,d⟩ := grid_exists (extension M g)
  have s := closedTests.project sys hc M g t e
  obtain ⟨f,l,R,N,p⟩ := finalPair.obtain_pair M g h d s
  obtain ⟨r,n⟩ := w X a e t s π d f l R N p
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,m,j⟩ := p
  have b := m.image.blocks
  exact ⟨_,_,_,_,_,_,_,_,_,_,d,b,j,(j.exact b).mpr r,(j.exact b).mpr n⟩

end IU13B2.Dyadic.InternalTree.Loom
