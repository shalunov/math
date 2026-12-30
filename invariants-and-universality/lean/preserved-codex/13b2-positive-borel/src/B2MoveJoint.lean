import B2MoveLiteral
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

structure movedMark (M : Presentation O) (g : Generic O S) (A γ d : (extension M g).obj)
    (χ : Formula) (B α β T k : V.obj) (J : V.obj → Prop) (Q H : (extension M g).obj) : Prop where
  parser : ∀ z, Formula.holds (extension M g).mem (push z ((extension M g).env d)) χ ↔
    sharpLiteralConstructible (extension M g) A z
  stock : marksWithGames M g A d B α β T Q H
  source : groundGood V B J
  bound : V.Ordinal k
  lifted : forcingTail (extension M g) (sharpMarkedGenericImage M g B)
    (checkedTail M g J k) (packetValue M g T) γ

theorem all_forcing_marks (h : hasMarkedTails V) (M : Presentation O) (g : Generic O S)
    (A γ : (extension M g).obj) (o : (extension M g).Ordinal γ) :
    ∃ d χ B α β T k J Q H, movedMark M g A γ d χ B α β T k J Q H := by
  obtain ⟨d,χ,B,α,β,T,Q,H,r,s⟩ := capture_all_marks M g A
  obtain ⟨J,k,b,m,t⟩ := s.1.good h o
  exact ⟨d,χ,B,α,β,T,k,J,Q,H,r,s,b,m,t⟩

theorem movedMark.true_class {A γ d Q H : (extension M g).obj}
    {χ : Formula} {J : V.obj → Prop} (a : movedMark M g A γ d χ B α β T k J Q H)
    (o : (extension M g).Ordinal γ) (m : (extension M g).sub A γ)
    (read : ∀ z, insidePredicate (extension M g).mem (sharpMarkedGenericImage M g B) d χ z ↔
      sharpLiteralConstructible (extension M g) A z) :
    forcingTail (extension M g) (sharpLiteralConstructible (extension M g) A)
      (checkedTail M g J k) (fun z => z = A) γ :=
  a.lifted.literal a.stock.1.right a.stock.1.left o m χ read

theorem movedMark.games [Countable V.obj] {P L U D₀ : V.obj} {φ ψ : Formula}
    (sys : Construction.System V P L U D₀ φ ψ) (hc : CH V)
    {M : Presentation (internalOrder sys.iter.orderOn)}
    {g : Generic (internalOrder sys.iter.orderOn) S}
    {A γ d Q H R : (extension M g).obj} {χ : Formula} {J : V.obj → Prop}
    (a : movedMark M g A γ d χ B α β T k J Q H)
    (t : closedTests (extension M g) R) (e : vertical (extension M g) R) :
    let E := extension M g
    let I := sharpMarkedGenericImage M g B
    ∀ π, Grid E π → ∃ f l r s, splitChart E π f l ∧
      ContinuousBits E f ∧ ContinuousBits E l ∧ I f ∧ I l ∧
      payoffInput E I Q π R f l r True ∧ payoffInput E I Q π R f l s False :=
  fun _ m => a.stock.2.2.both m (closedTests.project sys hc M g t e)

end IU13B2.Dyadic.InternalTree.Loom
