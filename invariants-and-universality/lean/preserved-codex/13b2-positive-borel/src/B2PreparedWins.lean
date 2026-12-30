import B2FinalPair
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

variable {I : V.obj → Prop}

theorem jointPlayers.byDelta (p : jointPlayers V I Q H π A f k R N) (w : deltaGames V) :
    won V R ∧ won V N :=
  ⟨w R p.positive.1.1 p.positive.2.2.1,w N p.negative.1.1 p.negative.2.2.1⟩

theorem actual_decisions (w : deltaGames (extension M g)) : twoDecisions M g := by
  intro X _ _ _ _ π _ f l R N p
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,j⟩ := p
  exact j.1.byDelta w

theorem final_decisions (w : deltaGames (extension M g)) : finalDecisions M g := by
  intro X _ _ _ _ π _ f l R N p
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,j⟩ := p
  exact j.1.byDelta w

theorem finalDecisions.tests [Countable V.obj] {P L U D₀ : V.obj} {φ ψ : Formula}
    (h : allLiteralTails V) (sys : Construction.System V P L U D₀ φ ψ) (hc : CH V)
    (M : Presentation (internalOrder sys.iter.orderOn))
    (g : Generic (internalOrder sys.iter.orderOn) S)
    (w : finalDecisions M g) : closedBT (extension M g) := by
  intro X a e t
  obtain ⟨π,d⟩ := grid_exists (extension M g)
  have s := closedTests.project sys hc M g t e
  obtain ⟨f,l,R,N,p⟩ := finalPair.obtain_pair M g h d s
  have r := w X a e t s π d f l R N p
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,j⟩ := p
  exact j.graph d (dyadic_agreement sys hc M g) a e t r

end IU13B2.Dyadic.InternalTree.Loom
