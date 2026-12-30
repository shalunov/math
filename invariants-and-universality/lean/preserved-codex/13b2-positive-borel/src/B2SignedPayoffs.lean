import B2BoundCoordinates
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

variable {I : V.obj → Prop} {β₀ : Prop}

structure signedPayoff (V : ZFCModel.{0}) (R : V.obj) : Prop where
  space : ∀ t, V.mem t R → ∃ x y, V.mem x (C V) ∧ V.mem y (C V) ∧ t = V.ordered x y
  projections : deltaTwoPair V R
  matrix : fourMatrix V (V.atPair R)
  opposite : fourMatrix V (fun x y => ¬V.atPair R x y)

theorem signedPayoff.onRegisters (p : signedPayoff V R) :
    registerProjection V (V.atPair R) ∧ registerProjection V (fun x y => ¬V.atPair R x y) :=
  ⟨p.matrix.onRegisters,p.opposite.onRegisters⟩

theorem payoffInput.signed (h : payoffInput V I Q π A f k R β₀) (d : Grid V π)
    (p : mountedSigns V A) (l : ContinuousBits V f) (r : ContinuousBits V k) :
    signedPayoff V R := by
  obtain ⟨a,b⟩ := comparisonGame.matrices p d (continuous_borel l) (continuous_borel r) β₀
  exact ⟨h.1.1,h.2.2.1,a.change (fun x y m n => (h.1.2 x y m n).symm),
    b.change (fun x y m n => not_congr (h.1.2 x y m n).symm)⟩

theorem jointPlayers.signedPayoffs (j : jointPlayers V I Q H π A f k R N)
    (d : Grid V π) (p : mountedSigns V A) : signedPayoff V R ∧ signedPayoff V N :=
  ⟨j.positive.signed d p j.left j.right,j.negative.signed d p j.left j.right⟩

end IU13B2.Dyadic.InternalTree.Loom
