import B2Wins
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

/-- The same pair criterion after CH preparation, using literal tails on
the prepared model. It does not ask for a new ground-good producer there. -/
def finalPair (M : Presentation O) (g : Generic O S)
    (X π f l R N : (extension M g).obj) :=
  let E := extension M g
  ∃ a Y R₀ γ f₀ A D t B α β T k J Q H,
    Marked E a Y R₀ γ f₀ A D t X ∧ sharpLiteralConstructible E A X ∧
    iteratedMark M g A γ B α β T k J Q H ∧
    cutPair E (sharpMarkedGenericImage M g B) (checkedTail M g J k)
      (packetValue M g T) Q H π X f l R N

theorem finalPair.obtain_pair (M : Presentation O) (g : Generic O S)
    (h : allLiteralTails V) {X π : (extension M g).obj}
    (d : Grid (extension M g) π) (s : mountedSigns (extension M g) X) :
    ∃ f l R N, finalPair M g X π f l R N := by
  obtain ⟨a,Y,R₀,γ,f₀,A,D,t₀,r⟩ := encode_root (extension M g) X
  obtain ⟨B,α,β,T,k,J,Q,H,z⟩ := h.exactNext M g A γ r.addresses.ord r.bounded
  obtain ⟨f,l,R,N,j,b⟩ := z.games d s
  exact ⟨f,l,R,N,a,Y,R₀,γ,f₀,A,D,t₀,B,α,β,T,k,J,Q,H,r,
    (sharp_marked_actual_packet_in r).1,z,j,b⟩

def finalDecisions (M : Presentation O) (g : Generic O S) :=
  let E := extension M g
  ∀ X, (∀ r, E.mem r X → ∃ x y, E.mem x (C E) ∧ E.mem y (C E) ∧ r = E.ordered x y) →
    vertical E X → closedTests E X → mountedSigns E X →
    ∀ π, Grid E π → ∀ f l R N, finalPair M g X π f l R N → won E R ∧ won E N

end IU13B2.Dyadic.InternalTree.Loom
