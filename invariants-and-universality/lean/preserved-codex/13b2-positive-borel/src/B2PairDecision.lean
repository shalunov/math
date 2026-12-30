import B2ExactFinal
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

variable {I J P₀ : V.obj → Prop}

/-- The two comparisons with one chart, in the image and every retained cut. -/
def cutPair (V : ZFCModel.{0}) (I J P₀ : V.obj → Prop) (Q H π X f l R N : V.obj) :=
  jointPlayers V I Q H π X f l R N ∧
    ∀ i, J i → ∃ Z, imageCut V I P₀ i Z ∧
      jointPlayers V (fun z => V.mem z Z) Q H π X f l R N

theorem cutPair.from_one_cut (p : cutPair V I J P₀ Q H π X f k R N)
    (i : J a) (w : ∀ Z, imageCut V I P₀ a Z →
      jointPlayers V (fun z => V.mem z Z) Q H π X f k R N →
      internalVictory V (fun x => V.mem x Z) R ∧
      internalVictory V (fun x => V.mem x Z) N) :
    won V R ∧ won V N := by
  obtain ⟨Z,z,h⟩ := p.2 _ i
  exact h.wins.mp (w Z z h)

theorem cutPair.graph (p : cutPair V I J P₀ Q H π X f k R N)
    (d : Grid V π) (t : DyadicAgreement V)
    (a : ∀ r, V.mem r X → ∃ x y, V.mem x (C V) ∧ V.mem y (C V) ∧ r = V.ordered x y)
    (e : vertical V X) (b : closedTests V X) (w : won V R ∧ won V N) :
    planeBorel V X :=
  p.1.verdict d t b e (fun _ m => (p.1.pairs _).mpr (a _ m)) w.1 w.2

end IU13B2.Dyadic.InternalTree.Loom
