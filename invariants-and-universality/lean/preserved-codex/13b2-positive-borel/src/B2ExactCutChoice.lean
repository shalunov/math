import B2CutHistories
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

/-- Either sign may be decided in a cut of its own, retaining the same
game, ordinal block, chart and input relation. -/
def someCutWin (V : ZFCModel.{0}) (I J P₀ : V.obj → Prop) (Q H π X f k R N W : V.obj) :=
  ∃ i Z, J i ∧ imageCut V I P₀ i Z ∧
    jointPlayers V (fun z => V.mem z Z) Q H π X f k R N ∧
    cutDetermined V (fun z => V.mem z Z) W

theorem cutPair.exact (p : cutPair V I J P₀ Q H π X f k R N)
    (t : longBlocks V J) :
    someCutWin V I J P₀ Q H π X f k R N W ↔ won V W := by
  constructor
  · rintro ⟨_,_,_,_,j,d⟩
    exact (cutDetermined.iff_won j.stock j.pairs).mp d
  intro w
  obtain ⟨F,_,_,z,_⟩ := t V.omega V.omega V.omega_ord V.omega_ord
  have i := (z _ V.laws.infinity.1.1).1
  obtain ⟨Z,h,j⟩ := p.2 _ i
  exact ⟨_,Z,i,h,j,(cutDetermined.iff_won j.stock j.pairs).mpr w⟩

theorem cutPair.plane (p : cutPair V I J P₀ Q H π X f k R N)
    (d : Grid V π) (t : DyadicAgreement V)
    (a : ∀ r, V.mem r X → ∃ x y, V.mem x (C V) ∧ V.mem y (C V) ∧ r = V.ordered x y)
    (e : vertical V X) (b : closedTests V X) (s : longBlocks V J)
    (v : someCutWin V I J P₀ Q H π X f k R N R)
    (w : someCutWin V I J P₀ Q H π X f k R N N) : planeBorel V X :=
  p.graph d t a e b ⟨(p.exact s).mp v,(p.exact s).mp w⟩

end IU13B2.Dyadic.InternalTree.Loom
