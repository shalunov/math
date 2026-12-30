import B2MoveComparison
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}

open StemCode Rise
variable {π A U D H L R Q K Z P F : V.obj}

def marksWithGames (M : Presentation O) (g : Generic O S) (A d : (extension M g).obj)
    (B α β T : V.obj) (Q H : (extension M g).obj) :=
  captures M g A d B α β T ∧ packetValue M g T (matrixStock (extension M g) Q H) ∧
    carriesGames (extension M g) (sharpMarkedGenericImage M g B) Q H

theorem capture_games (M : Presentation O) (g : Generic O S) (A d : (extension M g).obj) :
    ∃ B α β T Q H, marksWithGames M g A d B α β T Q H := by
  let E := extension M g
  obtain ⟨Q,q⟩ := E.cartesian (C E) (C E)
  obtain ⟨H,u⟩ := E.cartesian Q Q
  obtain ⟨B,α,β,T,h⟩ := capture_arbitrary M g A (E.pair d (matrixStock E Q H))
  obtain ⟨_,_,_,_,_,_,_,w⟩ := h.data
  have k := h.right.pair w.trans
  exact ⟨B,α,β,T,Q,H,⟨h.data,h.left,k.1,h.filter⟩,k.2,q,u,w.inner g,w.inside k.2⟩

theorem capture_all_marks (M : Presentation O) (g : Generic O S) (A : (extension M g).obj) :
    let E := extension M g
    ∃ d φ B α β T Q H, (∀ z, Formula.holds E.mem (push z (E.env d)) φ ↔
      sharpLiteralConstructible E A z) ∧ marksWithGames M g A d B α β T Q H := by
  intro E
  obtain ⟨d,φ,s⟩ := sharp_constructible_class_formula E A
  obtain ⟨B,α,β,T,Q,H,u⟩ := capture_games M g A d
  exact ⟨d,φ,B,α,β,T,Q,H,s,u⟩

theorem original_both_payoffs [Countable V.obj] {P L T D₀ : V.obj} {φ ψ : Formula}
    (sys : Construction.System V P L T D₀ φ ψ) (hc : CH V)
    (M : Presentation (internalOrder sys.iter.orderOn))
    (g : Generic (internalOrder sys.iter.orderOn) S)
    {A : (extension M g).obj} (t : closedTests (extension M g) A)
    (e : vertical (extension M g) A) (mark : (extension M g).obj) :
    let E := extension M g
    ∃ d χ B α β U Q H,
      (∀ z, Formula.holds E.mem (push z (E.env d)) χ ↔ sharpLiteralConstructible E mark z) ∧
      marksWithGames M g mark d B α β U Q H ∧
      ∀ π, Grid E π → ∃ f k R N, splitChart E π f k ∧ ContinuousBits E f ∧ ContinuousBits E k ∧
        sharpMarkedGenericImage M g B f ∧ sharpMarkedGenericImage M g B k ∧
        payoffInput E (sharpMarkedGenericImage M g B) Q π A f k R True ∧
        payoffInput E (sharpMarkedGenericImage M g B) Q π A f k N False := by
  intro E
  obtain ⟨d,χ,B,α,β,U,Q,H,s,h⟩ := capture_all_marks M g mark
  have j := closedTests.project sys hc M g t e
  exact ⟨d,χ,B,α,β,U,Q,H,s,h,fun _ m => h.2.2.both m j⟩

end IU13B2.Dyadic.InternalTree.Loom
