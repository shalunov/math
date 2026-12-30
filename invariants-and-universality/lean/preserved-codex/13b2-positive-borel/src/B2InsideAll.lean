import B2InsideAxes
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

theorem arbitrary_set_payoff_inputs [Countable V.obj] {P L U D₀ : V.obj} {φ ψ : Formula}
    (h : hasMarkedTails V) (sys : Construction.System V P L U D₀ φ ψ) (hc : CH V)
    (M : Presentation (internalOrder sys.iter.orderOn))
    (g : Generic (internalOrder sys.iter.orderOn) S) :
    let E := extension M g
    ∀ x : E.obj, ∃ a Y R γ f A D t B α β T k J Q H,
      Marked E a Y R γ f A D t x ∧ sharpLiteralConstructible E A x ∧
      preservedInput M g A γ B α β T k J Q H ∧
      bothAxes E (sharpMarkedGenericImage M g B) (checkedTail M g J k) (packetValue M g T) Q H := by
  intro E x
  obtain ⟨a,Y,R,γ,f,A,D,t,B,α,β,T,k,J,Q,H,m,c,r⟩ := preserve_all_sets h M g x
  exact ⟨a,Y,R,γ,f,A,D,t,B,α,β,T,k,J,Q,H,m,c,r,r.axes sys hc⟩

theorem single_source_payoff_inputs [Countable V.obj] {P L U D₀ : V.obj} {φ ψ : Formula}
    (sys : Construction.System V P L U D₀ φ ψ) (hc : CH V)
    (M : Presentation (internalOrder sys.iter.orderOn))
    (g : Generic (internalOrder sys.iter.orderOn) S)
    (A γ : (extension M g).obj) (o : (extension M g).Ordinal γ)
    (m : (extension M g).sub A γ) :
    let E := extension M g
    ∃ B α β T Q H, V.Ordinal β ∧ V.sub B β ∧
      (∃ (L : Lexicon E) (d : Formula), marksWithGames M g A (L.pack A) B α β T Q H ∧
        ∀ z, insidePredicate E.mem (sharpMarkedGenericImage M g B) (L.pack A) d z ↔
          sharpLiteralConstructible E A z) ∧
      ∀ J, groundGood V B J → ∃ k, preservedInput M g A γ B α β T k J Q H ∧
        bothAxes E (sharpMarkedGenericImage M g B) (checkedTail M g J k) (packetValue M g T) Q H := by
  intro E
  obtain ⟨L,B,α,β,T,Q,H,b,v,z,⟨d,q⟩,u⟩ := prepare_mark M g A γ o m
  refine ⟨B,α,β,T,Q,H,b,v,⟨L,d,z,q⟩,?_⟩
  intro J j
  obtain ⟨k,r⟩ := u J j
  exact ⟨k,r,r.axes sys hc⟩

end IU13B2.Dyadic.InternalTree.Loom
